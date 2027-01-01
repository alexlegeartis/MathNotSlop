import Select
import Mathlib.MeasureTheory.Measure.Real
open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section
namespace HJ
def PastEvent {m} (n : ℕ) (E : Set (Sample m)) : Prop :=
  ∀ a b, Agree n a b → (a∈E ↔ b∈E)

-- The usual branching property for a fixed descendant, conditioned on
-- events determined by the strict ancestor-level life histories.
-- This is an explicit known probabilistic input, not a random-selection law.
def ProductLaw {m} (μ : Measure (Sample m)) : Prop :=
  ∀ r (w : Word m), w.length=r →
    ∀ E F : Set (Sample m), MeasurableSet E → MeasurableSet F → PastEvent r E →
    μ.real (E ∩ (fun a => shift a w) ⁻¹' F)=μ.real E*μ.real F

lemma selected_factor {m} {μ : Measure (Sample m)} [IsProbabilityMeasure μ]
    (laws : ProductLaw μ) (hm : 0<m) (r j : ℕ)
    {E F : Set (Sample m)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hPast : PastEvent (j*r) E) :
    μ.real (E ∩ (fun a => shift a (selected hm r a j)) ⁻¹' F)=μ.real E*μ.real F := by
  let W := words m (j*r)
  let A (w : Word m) := E ∩ {a | selected hm r a j=w}
  let B (w : Word m) := A w ∩ (fun a => shift a w) ⁻¹' F
  have hA (w : Word m) : MeasurableSet (A w) := hE.inter (selected_fibers hm r j w)
  have hB (w : Word m) : MeasurableSet (B w) := (hA w).inter ((shift_meas w) hF)
  have hPA (w : Word m) : PastEvent (j*r) (A w) := by
    intro a b hab
    simp only [A,mem_inter_iff,Set.mem_setOf_eq,hPast a b hab,selected_congr hm hab]
  have hDisA : Set.PairwiseDisjoint (↑W : Set (Word m)) A := by
    intro w hw v hv hne
    refine Set.disjoint_left.mpr ?_
    intro a ha hb
    exact hne (ha.2.symm.trans hb.2)
  have hDisB : Set.PairwiseDisjoint (↑W : Set (Word m)) B := by
    intro w hw v hv hne
    exact (hDisA hw hv hne).mono (fun a h => h.1) (fun a h => h.1)
  have hUA : (⋃ w∈W, A w)=E := by
    ext a
    constructor
    · simp [A]; aesop
    · intro ha
      apply Set.mem_iUnion.mpr
      refine ⟨selected hm r a j,Set.mem_iUnion.mpr ?_⟩
      exact ⟨mem_words.mpr (selected_len hm r a j),ha,rfl⟩
  have hUB : (⋃ w∈W,B w)=E ∩ (fun a => shift a (selected hm r a j)) ⁻¹' F := by
    ext a
    simp only [mem_iUnion,mem_inter_iff,Set.mem_preimage]
    constructor
    · rintro ⟨w,hw,hb⟩
      change (a∈E ∧ selected hm r a j=w) ∧ shift a w∈F at hb
      exact ⟨hb.1.1,by rw [hb.1.2]; exact hb.2⟩
    · rintro ⟨ha,hf⟩
      refine ⟨selected hm r a j,mem_words.mpr (selected_len hm r a j),?_,hf⟩
      exact ⟨ha,rfl⟩
  have hsumA := measureReal_biUnion_finset (μ:=μ) hDisA (fun w _ => hA w)
  rw [hUA] at hsumA
  rw [←hUB,measureReal_biUnion_finset hDisB (fun w _ => hB w)]
  calc
    (∑ w ∈ W, μ.real (B w)) = ∑ w ∈ W, μ.real (A w)*μ.real F := by
      apply Finset.sum_congr rfl
      intro w hw
      exact laws (j*r) w (mem_words.mp hw) (A w) F (hA w) hF (hPA w)
    _ = (∑ w ∈ W, μ.real (A w))*μ.real F := (Finset.sum_mul ..).symm
    _ = μ.real E*μ.real F := by rw [←hsumA]

def Rect {Ω : Type*} (X : ℕ → Ω → ℝ×ℝ) (S : ℕ → Set (ℝ×ℝ)) (n : ℕ) : Set Ω :=
  {a | ∀ i<n, X i a∈S i}
lemma rect_meas {Ω : Type*} [MeasurableSpace Ω] {X : ℕ→Ω→ℝ×ℝ} {S : ℕ→Set (ℝ×ℝ)}
    (hX : ∀ i, Measurable (X i)) (hS : ∀ i, MeasurableSet (S i)) (n : ℕ) :
    MeasurableSet (Rect X S n) := by
  unfold Rect
  rw [Set.setOf_forall]
  refine MeasurableSet.iInter fun i => ?_
  by_cases hi : i<n
  · simp only [hi,true_implies]
    exact hX i (hS i)
  · simp [hi]
@[simp] lemma rect_zero {Ω} (X : ℕ→Ω→ℝ×ℝ) (S : ℕ→Set (ℝ×ℝ)) : Rect X S 0=univ := by ext a; simp [Rect]
lemma rect_succ {Ω} (X : ℕ→Ω→ℝ×ℝ) (S : ℕ→Set (ℝ×ℝ)) (n : ℕ) :
    Rect X S (n+1)=Rect X S n ∩ X n ⁻¹' S n := by
  ext a
  change (∀ i<n+1, X i a∈S i) ↔ ((∀ i<n, X i a∈S i) ∧ X n a∈S n)
  exact ⟨fun h => ⟨fun i hi => h i (by omega),h n (by omega)⟩,
    fun ⟨h,h'⟩ i hi => if H : i=n then H.symm ▸ h' else h i (by omega)⟩

-- The finite initial-rectangle definition is equivalent to independent
-- identically distributed random vectors, by taking unused factors to be univ.
def IidRect {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ→Ω→ℝ×ℝ) (Y : Ω→ℝ×ℝ) : Prop :=
  ∀ n S, (∀ i, MeasurableSet (S i)) →
    μ.real (Rect X S n)=∏ i∈range n, μ.real (Y ⁻¹' S i)

lemma block_iid {m} {μ : Measure (Sample m)} [IsProbabilityMeasure μ]
    (laws : ProductLaw μ) (hm : 0<m) {r : ℕ} (hr : 0<r) :
    IidRect μ (block hm r) (fun a => (M hm r a,mark a)) := by
  intro n S hS
  induction n with
  | zero => simp
  | succ n ih =>
    let E := Rect (block hm r) S n
    let F := (fun a => (M hm r a,mark a)) ⁻¹' S n
    have hE : MeasurableSet E := rect_meas (block_meas hm r) hS n
    have hF : MeasurableSet F := pair_meas hm r (hS n)
    have hPast : PastEvent (n*r) E := by
      intro a b hab
      change (∀ i<n, block hm r i a∈S i) ↔ ∀ i<n, block hm r i b∈S i
      constructor
      · intro H i hi
        have h := block_congr hm hr (hab.mono (Nat.mul_le_mul_right _ (show i+1≤n by omega)))
        rw [←h]
        exact H i hi
      · intro H i hi
        have h := block_congr hm hr (hab.mono (Nat.mul_le_mul_right _ (show i+1≤n by omega)))
        rw [h]
        exact H i hi
    rw [rect_succ,Finset.prod_range_succ]
    change μ.real (E ∩ (fun a => shift a (selected hm r a n)) ⁻¹' F)=
      (∏ i∈range n, μ.real ((fun a => (M hm r a,mark a)) ⁻¹' S i))*μ.real F
    rw [selected_factor laws hm r n hE hF hPast]
    change μ.real (Rect (block hm r) S n)*μ.real F=_
    rw [ih]
end HJ
