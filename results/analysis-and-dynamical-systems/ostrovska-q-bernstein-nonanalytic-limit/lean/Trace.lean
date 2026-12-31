import Compatibility
import Mathlib.Analysis.SpecialFunctions.Sqrt
open Filter Set
open scoped Topology
noncomputable section
namespace QB

-- Classical Tietze bounded real extension: Munkres, Topology (2nd ed), Thm. 35.1(a).
def TietzeBound : Prop := ∀ (S : Set ℝ), IsClosed S → ∀ g : ℝ→ℝ, ContinuousOn g S →
  ∀ c : ℝ, 0<c → (∀ x∈S, |g x| ≤ c) → ∃ h : ℝ→ℝ, Continuous h ∧ EqOn h g S ∧ ∀ x, |h x| ≤ c

def E (t : ℕ→ℝ) : Set ℝ := insert 0 (Set.range t)
def Trace (q : ℝ) (t : ℕ→ℝ) : Prop := StrictAnti t ∧ Tendsto t atTop (𝓝 0) ∧
  ∀ j, t j∈Ioo (0:ℝ) 1 ∧ t j∉A q

theorem trace_exists {q : ℝ} (hq : 1<q) : ∃ t : ℕ→ℝ, Trace q t := by
  have H : ∀ j : ℕ, ∃ x : ℝ, x∈Ioo (invPow q (j+2)) (invPow q (j+1)) ∧ x∉A q := by
    intro j
    by_contra! h
    have Hsub : Ioo (invPow q (j+2)) (invPow q (j+1)) ⊆ A q := fun x hx => h x hx
    have Hc := (A_countable q).mono Hsub
    exact (not_le_of_gt ((invPow_strictAnti hq) (show j+1<j+2 by omega))) (by simpa using Hc)
  choose t ht using H
  refine ⟨t,?_,?_,?_⟩
  · intro j k hjk
    have H1 := (ht j).1.1
    have H2 := (ht k).1.2
    have H3 := (invPow_strictAnti hq).antitone (show j+2≤k+1 by omega)
    linarith
  · have H0 : ∀ j, 0≤t j := fun j=>le_of_lt (lt_trans (invPow_pos hq _) (ht j).1.1)
    have H1 : ∀ j, t j ≤ invPow q (j+1) := fun j=>(ht j).1.2.le
    exact squeeze_zero H0 H1 ((invPow_tendsto hq).comp (tendsto_atTop_mono (fun j=>Nat.le_succ j) tendsto_id))
  · intro j
    exact ⟨⟨lt_trans (invPow_pos hq _) (ht j).1.1, lt_of_lt_of_le (ht j).1.2 (invPow_le_one hq _)⟩,(ht j).2⟩

theorem E_closed {q : ℝ} {t : ℕ→ℝ} (ht : Trace q t) : IsClosed (E t) := ht.2.1.isCompact_insert_range.isClosed

theorem E_subset {q : ℝ} {t : ℕ→ℝ} (ht : Trace q t) : E t⊆I := by
  rintro x (rfl|⟨j,rfl⟩)
  · simp [I]
  · exact ⟨(ht.2.2 j).1.1.le,(ht.2.2 j).1.2.le⟩

theorem trace_intersection {q : ℝ} {t : ℕ→ℝ} (ht : Trace q t) {x : ℝ} (hx : x∈E t) (ha : x∈A q) : x=0 := by
  rcases hx with h|⟨j,rfl⟩
  · exact h
  · exact False.elim ((ht.2.2 j).2 ha)

theorem J_in_A (q : ℝ) : J q⊆A q := subset_union_left

theorem sample_in_A (q : ℝ) {n k : ℕ} (hk : k≤n) : node q n k∈A q :=
  Or.inr (mem_iUnion.mpr ⟨n,k,hk,rfl⟩)

theorem zero_in_A (q : ℝ) : (0:ℝ)∈A q := Or.inl (Or.inl rfl)
theorem grid_in_A (q : ℝ) (l : ℕ) : invPow q l∈A q := Or.inl (Or.inr ⟨l,rfl⟩)

theorem initial_good (T : TietzeBound) {q : ℝ} (hq : 1<q) (M : ℕ) {t : ℕ→ℝ} (ht : Trace q t) :
    ∃ f, Good q M t f := by
  classical
  let g : ℝ→ℝ := fun x => if x∈A q then 0 else Real.sqrt x
  have hA : EqOn g (fun _=>0) (A q) := fun x hx => if_pos hx
  have hE : EqOn g Real.sqrt (E t) := by
    intro x hx
    by_cases H : x∈A q
    · have h := trace_intersection ht hx H
      subst x; dsimp [g]; rw [if_pos H,Real.sqrt_zero]
    · exact if_neg H
  have hc : ContinuousOn g (A q∪E t) :=
    (continuous_const.continuousOn.congr hA).union_of_isClosed (Real.continuous_sqrt.continuousOn.congr hE) (A_closed hq) (E_closed ht)
  have hb : ∀ x∈A q∪E t, |g x| ≤ 1 := by
    intro x hx
    rcases hx with hx|hx
    · rw [hA hx,abs_zero]; norm_num
    · rw [hE hx,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (Real.sqrt_le_one).2 (E_subset ht hx).2
  obtain ⟨f,hf,heq,hbound⟩ := T _ ((A_closed hq).union (E_closed ht)) g hc 1 (by norm_num) hb
  have hz : ∀ x∈A q, f x=0 := fun x hx => (heq (Or.inl hx)).trans (hA hx)
  refine ⟨f,hf,hz _ (zero_in_A q),fun l hl=>hz _ (grid_in_A q l),?_,?_⟩
  · rintro x ⟨n,m,k,l,hk0,hk,hl0,hl,hnm,heq',heq''⟩
    rw [heq']; exact hz _ (sample_in_A q hk.le)
  · intro j
    have hj : t j∈E t := Or.inr ⟨j,rfl⟩
    exact (heq (Or.inr hj)).trans (hE hj)

end QB
