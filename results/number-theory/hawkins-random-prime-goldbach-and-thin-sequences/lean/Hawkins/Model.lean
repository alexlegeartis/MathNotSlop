import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ConditionalExpectation
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# The Hawkins sieve

Index k denotes the integer k+2. The sample ω j i says whether the sieve
row i spares column j. Only rows i < j that survived are ever consulted.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology
namespace Hawkins

abbrev Column := ℕ → Bool
abbrev Ω := ℕ → Column

def keep (i : ℕ) : ℝ≥0 := (i + 1 : ℝ≥0) / (i + 2 : ℝ≥0)

lemma keep_le (i : ℕ) : keep i ≤ 1 := by
  rw [keep, div_le_iff₀ (by positivity), one_mul]
  exact add_le_add_right (by norm_num) _

def coin (i : ℕ) : Measure Bool := (PMF.bernoulli (keep i) (keep_le i)).toMeasure
instance (i : ℕ) : IsProbabilityMeasure (coin i) := by unfold coin; infer_instance

def columnLaw : Measure Column := Measure.infinitePi coin
instance : IsProbabilityMeasure columnLaw := by unfold columnLaw; infer_instance

def law : Measure Ω := Measure.infinitePi (fun _ : ℕ => columnLaw)
instance : IsProbabilityMeasure law := by unfold law; infer_instance

def passes (s : Finset ℕ) : Set Column := Set.pi (↑s : Set ℕ) (fun _ => {true})

lemma passes_meas (s : Finset ℕ) : MeasurableSet (passes s) :=
  MeasurableSet.pi s.countable_toSet fun _ _ => measurableSet_singleton _

lemma passes_prob (s : Finset ℕ) : columnLaw.real (passes s) =
    ∏ i ∈ s, (i + 1 : ℝ) / (i + 2 : ℝ) := by
  unfold Measure.real columnLaw passes
  rw [Measure.infinitePi_pi coin (fun _ _ => measurableSet_singleton _), ENNReal.toReal_prod]
  simp [coin, keep, ENNReal.toReal_add]

open scoped Classical in
def past : ℕ → Ω → Finset ℕ
  | 0, _ => ∅
  | n+1, ω => if ω n ∈ passes (past n ω) then insert n (past n ω) else past n ω

/-- An actual integer (with the shift removed) survives the random sieve. -/
def RandomPrime (ω : Ω) (p : ℕ) : Prop :=
  2 ≤ p ∧ ω (p-2) ∈ passes (past (p-2) ω)

open scoped Classical in
def X (n : ℕ) (ω : Ω) : ℝ := if ω n ∈ passes (past n ω) then 1 else 0

def M (n : ℕ) (ω : Ω) : ℝ := ∏ i ∈ past n ω, (i + 2 : ℝ) / (i + 1 : ℝ)

lemma mem_past (i n : ℕ) (ω : Ω) :
    i ∈ past n ω ↔ i < n ∧ ω i ∈ passes (past i ω) := by
  induction n with
  | zero => simp [past]
  | succ n ih =>
    rw [past]
    split_ifs with h <;> by_cases hi : i = n
    · subst i; simp [h]
    · simp [hi, ih, le_iff_lt_or_eq]
    · subst i; simp [ih, h]
    · simp [hi, ih, le_iff_lt_or_eq]

lemma X_cases (n : ℕ) (ω : Ω) : X n ω = 0 ∨ X n ω = 1 := by
  unfold X
  split <;> simp

lemma X_one (n : ℕ) (ω : Ω) : X n ω = 1 ↔ RandomPrime ω (n + 2) := by
  simp [X, RandomPrime]

lemma X_nonneg (n : ℕ) (ω : Ω) : 0 ≤ X n ω := by rcases X_cases n ω with h|h <;> simp [h]
lemma X_le (n : ℕ) (ω : Ω) : X n ω ≤ 1 := by rcases X_cases n ω with h|h <;> simp [h]
lemma M_pos (n : ℕ) (ω : Ω) : 0 < M n ω := by unfold M; positivity

lemma M_step (n : ℕ) (ω : Ω) :
    M (n+1) ω = M n ω + (M n ω * X n ω) / (n+1 : ℝ) := by
  have hn : n ∉ past n ω := by simp [mem_past]
  unfold M X
  rw [past]
  split_ifs <;> simp [prod_insert hn]
  field_simp
  ring

lemma M_mono (ω : Ω) : Monotone (fun n => M n ω) :=
  monotone_nat_of_le_succ fun n => by
    rw [M_step]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (M_pos n ω).le (X_nonneg n ω))
      (by positivity))

lemma M_ge (n : ℕ) (ω : Ω) : 1 ≤ M n ω := by
  simpa [M, past] using M_mono ω (Nat.zero_le n)

def col (n : ℕ) := MeasurableSpace.comap (fun ω : Ω => ω n) (inferInstance : MeasurableSpace Column)

lemma col_le (n : ℕ) : col n ≤ (inferInstance : MeasurableSpace Ω) :=
  (measurable_pi_apply n).comap_le

/-- Information strictly before column n. -/
def hist : Filtration ℕ (inferInstance : MeasurableSpace Ω) where
  seq n := ⨆ i ∈ Set.Iio n, col i
  mono' := fun _ _ h => iSup₂_mono' fun i hi => ⟨i, lt_of_lt_of_le hi h, le_rfl⟩
  le' _ := iSup₂_le fun i _ => col_le i

lemma independent (n : ℕ) : Indep (col n) (hist n) law := by
  have hi : iIndep col law :=
    iIndepFun_infinitePi (P := fun _ : ℕ => columnLaw) (X := fun _ => id)
      (fun _ => measurable_id)
  have h := indep_iSup_of_disjoint (m := col) col_le hi
    (show Disjoint ({n} : Set ℕ) (Set.Iio n) by simp)
  rwa [_root_.iSup_singleton] at h

lemma past_meas (n : ℕ) (s : Finset ℕ) :
    MeasurableSet[hist n] {ω | past n ω = s} := by
  induction n generalizing s with
  | zero =>
    simp only [past]
    by_cases h : (∅ : Finset ℕ) = s <;> simp [h]
  | succ n ih =>
    have hc : col n ≤ hist (n+1) := le_iSup₂_of_le n (show n ∈ Set.Iio (n+1) by simp) le_rfl
    have ha : ∀ t : Finset ℕ, MeasurableSet[hist (n+1)] {ω | past n ω = t} :=
      fun t => hist.mono (Nat.le_succ _) _ (ih t)
    have hb : MeasurableSet[hist (n+1)] {ω : Ω | ω n ∈ passes (past n ω)} := by
      rw [show {ω : Ω | ω n ∈ passes (past n ω)} =
        ⋃ t : Finset ℕ, {ω : Ω | past n ω = t} ∩ {ω : Ω | ω n ∈ passes t} by
          ext ω; simp]
      exact MeasurableSet.iUnion fun t => (ha t).inter
        (hc _ ⟨passes t, passes_meas t, rfl⟩)
    have hd : MeasurableSet[hist (n+1)] {ω | insert n (past n ω) = s} := by
      rw [show {ω | insert n (past n ω) = s} =
        ⋃ t : {t : Finset ℕ // insert n t = s}, {ω | past n ω = t.val} by
          ext ω; simp [Subtype.exists]]
      exact MeasurableSet.iUnion fun t => ha t.val
    rw [show {ω | past (n+1) ω = s} = ({ω : Ω | ω n ∈ passes (past n ω)} ∩
      {ω | insert n (past n ω) = s}) ∪ ({ω : Ω | ω n ∈ passes (past n ω)}ᶜ ∩
      {ω | past n ω = s}) by ext ω; simp [past, ite_eq_iff]]
    exact (hb.inter hd).union (hb.compl.inter (ha s))


/-- A real observable of the finite record of hits. -/
def Known (n : ℕ) (f : Ω → ℝ) : Prop := f.FactorsThrough (past n)

variable {n m : ℕ} {f g : Ω → ℝ}

lemma Known.meas (h : Known n f) : Measurable[hist n] f := by
  obtain ⟨u, rfl⟩ := (Function.factorsThrough_iff _).mp h
  intro s _
  rw [show (u ∘ past n) ⁻¹' s = ⋃ t : {t // u t ∈ s}, {ω | past n ω = t.val} by
    ext ω; simp [Subtype.exists]]
  exact MeasurableSet.iUnion fun t => past_meas n t.val

lemma Known.int (h : Known n f) : Integrable f law := by
  have hm : AEStronglyMeasurable f law := (h.meas.mono (hist.le n) le_rfl).aestronglyMeasurable
  obtain ⟨u, rfl⟩ := (Function.factorsThrough_iff _).mp h
  let S := (range n).powerset
  obtain ⟨c,hc⟩ := (S.finite_toSet.image (fun t => ‖u t‖)).bddAbove
  refine Integrable.of_bound hm c (ae_of_all _ fun ω => hc ⟨past n ω, ?_, rfl⟩)
  exact mem_powerset.mpr fun i hi => mem_range.mpr ((mem_past i n ω).mp hi).1

lemma Known.mono (hf : Known n f) (h : n ≤ m) : Known m f := by
  intro ω η hω
  apply hf
  ext i
  by_cases hi : i < n
  · have hm : i < m := hi.trans_le h
    simpa [mem_past, hi, hm] using (show i ∈ past m ω ↔ i ∈ past m η by rw [hω])
  · simp [mem_past, hi]

lemma known_const (n : ℕ) (r : ℝ) : Known n (fun _ => r) := fun _ _ _ => rfl
lemma Known.add (hf : Known n f) (hg : Known n g) : Known n (fun ω => f ω + g ω) :=
  fun _ _ h => congrArg₂ (· + ·) (hf h) (hg h)
lemma Known.mul (hf : Known n f) (hg : Known n g) : Known n (fun ω => f ω * g ω) :=
  fun _ _ h => congrArg₂ (· * ·) (hf h) (hg h)
lemma Known.sub (hf : Known n f) (hg : Known n g) : Known n (fun ω => f ω - g ω) :=
  fun _ _ h => congrArg₂ (· - ·) (hf h) (hg h)
lemma Known.pow (hf : Known n f) (k : ℕ) : Known n (fun ω => f ω ^ k) :=
  fun _ _ h => congrArg (· ^ k) (hf h)
lemma Known.inv (hf : Known n f) : Known n (fun ω => (f ω)⁻¹) :=
  fun _ _ h => congrArg Inv.inv (hf h)

lemma M_known (n : ℕ) : Known n (M n) := by
  intro ω η h
  unfold M
  rw [h]

lemma X_known (n : ℕ) : Known (n+1) (X n) := by
  intro ω η h
  have h' : ω n ∈ passes (past n ω) ↔ η n ∈ passes (past n η) := by
    simpa [mem_past] using (show n ∈ past (n+1) ω ↔ n ∈ past (n+1) η by rw [h])
  unfold X
  split_ifs with h₁ h₂ h₂ <;> tauto

def test (n : ℕ) (s : Finset ℕ) : Ω → ℝ :=
  {ω : Ω | ω n ∈ passes s}.indicator (fun _ => 1)

lemma test_meas (n : ℕ) (s : Finset ℕ) :
    MeasurableSet[col n] {ω : Ω | ω n ∈ passes s} := ⟨passes s, passes_meas s, rfl⟩

lemma cond_test (n : ℕ) (s : Finset ℕ) :
    law[test n s | hist n] =ᵐ[law] fun _ => columnLaw.real (passes s) := by
  have h : StronglyMeasurable[col n] (test n s) :=
    stronglyMeasurable_const.indicator (test_meas n s)
  refine (condExp_indep_eq (col_le n) (hist.le n) h (independent n)).trans ?_
  have hp : MeasurePreserving (fun ω : Ω => ω n) law columnLaw :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => columnLaw) n
  refine ae_of_all _ fun ω => ?_
  change (∫ x, {ω : Ω | ω n ∈ passes s}.indicator (1 : Ω → ℝ) x ∂law) = _
  rw [integral_indicator_one (col_le n _ (test_meas n s))]
  exact congrArg ENNReal.toReal (hp.measure_preimage (passes_meas s).nullMeasurableSet)

/-- The one-column law, deduced from the independent row coins. -/
theorem cond_X (n : ℕ) : law[X n | hist n] =ᵐ[law] fun ω => (M n ω)⁻¹ := by
  have h (s : Finset ℕ) : ∀ᵐ ω ∂law, past n ω = s →
      law[X n | hist n] ω = columnLaw.real (passes s) := by
    let A := {ω | past n ω = s}
    have he : A.indicator (X n) = A.indicator (test n s) := by
      ext ω
      by_cases hw : past n ω = s
      · subst s; simp [A, Set.indicator, test, X]
      · simp [A, Set.indicator, hw]
    have hi : Integrable (test n s) law :=
      (integrable_const (1 : ℝ)).indicator (col_le n _ (test_meas n s))
    have hc := condExp_indicator (X_known n).int (past_meas n s)
    change law[A.indicator (X n) | hist n] =ᵐ[law] _ at hc
    rw [he] at hc
    filter_upwards [hc, condExp_indicator hi (past_meas n s), cond_test n s]
      with ω h₁ h₂ h₃ hw
    have heq := h₁.symm.trans h₂
    simpa [Set.indicator, hw, h₃] using heq
  filter_upwards [ae_all_iff.mpr h] with ω hw
  rw [hw _ rfl, passes_prob, M, ← Finset.prod_inv_distrib]
  simp [inv_div]

end Hawkins
