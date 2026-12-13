import BarrierConcreteLower
open scoped BigOperators
namespace OSP.Erdos413

noncomputable def relaxedPublishedCount (ε C : ℝ) (x : ℕ) : ℕ := by
  classical
  let m := numberLabels ε (scaleL x)
  exact ((Finset.Ioc m x).filter (fun n => ∀ j : ℕ, 1≤j → j≤m →
    countWindowDivisors (primeWindow ε C x) n j ≤ ⌊(j:ℝ)/ε⌋₊)).card

noncomputable def trueBarrierCount (ε : ℝ) (f : ℕ → ℕ) (x : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 x).filter (actualBarrier ε f)).card

open scoped Classical in
theorem window_relaxation_iff (ε C : ℝ) (x n : ℕ)
    (hm : 2≤numberLabels ε (scaleL x)) (hn : numberLabels ε (scaleL x)<n) :
    let m := numberLabels ε (scaleL x)
    let P := primeWindow ε C x
    (∀ j : Fin m, ((P.filter (fun p => residueLabel m (n%p)=some j)).card) ≤
      labelCount ε j.val) ↔
    (∀ j : ℕ, 1≤j → j≤m → countWindowDivisors P n j ≤ ⌊(j:ℝ)/ε⌋₊) := by
  classical
  dsimp only
  let m := numberLabels ε (scaleL x)
  have Hm : m≤m^4 := by
    calc
      _ ≤ m*m := by nlinarith
      _ = m^2 := by ring
      _ ≤ m^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hp p (h:p∈primeWindow ε C x) : m<p := Hm.trans_lt (primeWindow_mem_lower h)
  constructor
  · intro H j hj hJ
    let i : Fin m := ⟨j-1, by omega⟩
    have HI := H i
    rw [count_window_residues _ _ _ _ hn hp] at HI
    have hie : i.val+1=j := by dsimp [i];omega
    simpa [labelCount,hie] using HI
  · intro H j
    rw [count_window_residues _ _ _ _ hn hp]
    exact H (j.val+1) (by omega) (Nat.succ_le_of_lt j.isLt)

open scoped Classical in
theorem published_count_comparison (ε C : ℝ) (x : ℕ)
    (hm : 2≤numberLabels ε (scaleL x)) :
    relaxedCount ε C x ≤ relaxedPublishedCount ε C x + (numberLabels ε (scaleL x)+1) ∧
    relaxedPublishedCount ε C x ≤ relaxedCount ε C x + 1 := by
  classical
  let m := numberLabels ε (scaleL x)
  let P := primeWindow ε C x
  let a := (Finset.range x).filter (fun n => ∀ j : Fin m,
    ((P.filter (fun p => residueLabel m (n%p)=some j)).card) ≤ labelCount ε j.val)
  let b := (Finset.Ioc m x).filter (fun n => ∀ j : ℕ, 1≤j → j≤m →
    countWindowDivisors P n j ≤ ⌊(j:ℝ)/ε⌋₊)
  change a.card ≤ b.card+(m+1) ∧ b.card≤a.card+1
  constructor
  · have H : a ⊆ b ∪ Finset.range (m+1) := by
      intro n h
      obtain ⟨hx,hh⟩ := Finset.mem_filter.mp h
      by_cases hn : m<n
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨hn,(Finset.mem_range.mp hx).le⟩,
            (window_relaxation_iff ε C x n hm hn).mp hh⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_range.mpr (by omega)))
    exact (Finset.card_le_card H).trans (by simpa using Finset.card_union_le b (Finset.range (m+1)))
  · have H : b ⊆ a ∪ {x} := by
      intro n h
      obtain ⟨hI,hh⟩ := Finset.mem_filter.mp h
      obtain ⟨hn,hx⟩ := Finset.mem_Ioc.mp hI
      rcases lt_or_eq_of_le hx with hx|rfl
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hx,(window_relaxation_iff ε C x n hm hn).mpr hh⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self _))
    exact (Finset.card_le_card H).trans (by simpa using Finset.card_union_le a ({x}:Finset ℕ))

theorem true_count_comparison {ε : ℝ} (hε : 0<ε) (C : ℝ) (x : ℕ) (f : ℕ → ℕ)
    (hω : ∀ n,omegaDistinct n≤f n) :
    trueBarrierCount ε f x ≤ relaxedPublishedCount ε C x+(numberLabels ε (scaleL x)+1) := by
  classical
  dsimp only [trueBarrierCount,relaxedPublishedCount]
  let m := numberLabels ε (scaleL x)
  let P := primeWindow ε C x
  let b := (Finset.Ioc m x).filter (fun n => ∀ j : ℕ, 1≤j → j≤m →
    countWindowDivisors P n j ≤ ⌊(j:ℝ)/ε⌋₊)
  have H : ((Finset.Icc 1 x).filter (actualBarrier ε f)) ⊆ b ∪ Finset.range (m+1) := by
    intro n h
    obtain ⟨hx,hh⟩ := Finset.mem_filter.mp h
    by_cases hn : m<n
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨hn,(Finset.mem_Icc.mp hx).2⟩,
          barrier_implies_relaxation hε P f hω hn (fun p hp => primeWindow_mem_prime hp) hh⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_range.mpr (by omega)))
  exact (Finset.card_le_card H).trans (by simpa using Finset.card_union_le b (Finset.range (m+1)))

#print axioms published_count_comparison
#print axioms true_count_comparison
end OSP.Erdos413
