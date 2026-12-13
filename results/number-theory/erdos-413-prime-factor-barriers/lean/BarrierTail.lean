import BarrierSymmetric
import Mathlib.Algebra.Ring.Parity
open scoped BigOperators
namespace OSP.Erdos413

theorem symmetric_adjacent_gap {ι : Type*} (P : Finset ι) (w : ι → ℝ) (k : ℕ) :
    symTrunc P w (2*k) - symTrunc P w (2*k+1) =
      ∑ t ∈ P.powersetCard (2*k+1), ∏ p ∈ t, w p := by
  classical
  unfold symTrunc
  rw [← Finset.sum_sub_distrib, Finset.powersetCard_eq_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases h : t.card ≤ 2*k
  · have hh : t.card ≤ 2*k+1 := by omega
    have hne : t.card ≠ 2*k+1 := by omega
    simp [h,hh,hne]
  · by_cases hh : t.card = 2*k+1
    · have hhh : t.card ≤ 2*k+1 := hh.le
      have ho : Odd (2*k+1) := ⟨k, rfl⟩
      simp [h,hhh,hh,ho.neg_one_pow]
    · have hn : ¬ t.card ≤ 2*k+1 := by omega
      simp [h,hn,hh]

theorem symmetric_weighted_tail {ι : Type*} (P : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ P, w i ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    0 ≤ symTrunc P w (2*k) - (∏ i ∈ P, (1-w i)) ∧
    symTrunc P w (2*k) - (∏ i ∈ P, (1-w i)) ≤
      ∑ t ∈ P.powersetCard (2*k+1), ∏ p ∈ t, w p := by
  obtain ⟨h0,h1⟩ := symmetric_bonferroni P w hw
  refine ⟨sub_nonneg.mpr (h0 k), ?_⟩
  rw [← symmetric_adjacent_gap]
  exact sub_le_sub_left (h1 k) _

#print axioms symmetric_weighted_tail
end OSP.Erdos413
