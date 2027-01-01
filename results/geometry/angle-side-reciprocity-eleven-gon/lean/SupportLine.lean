import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
open Finset
/-- Cross products of the following n edges in cyclic order. -/
theorem prefix_left (x : ℕ → ℝ) (n k : ℕ) (hk : 0 < k) (hlt : k < n)
    (first : 0 < x 0) (last : x (n-1) < 0)
    (signs : ∀ i j, i ≤ j → j < n → x i < 0 → x j ≤ 0)
    (closed : ∑ i ∈ range n, x i = 0) :
    0 < ∑ i ∈ range k, x i := by
  by_cases h : ∀ i ∈ range k, 0 ≤ x i
  · exact sum_pos' h ⟨0, mem_range.mpr hk, first⟩
  push_neg at h
  obtain ⟨i,hi,hi'⟩ := h
  have htail : 0 < ∑ j ∈ Ico k n, -x j := by
    apply sum_pos'
    · intro j hj
      exact neg_nonneg.mpr (signs i j ((mem_range.mp hi).le.trans (mem_Ico.mp hj).1) (mem_Ico.mp hj).2 hi')
    · exact ⟨n-1, mem_Ico.mpr (by omega), neg_pos.mpr last⟩
  rw [sum_neg_distrib] at htail
  have heq := sum_range_add_sum_Ico x hlt.le
  rw [closed] at heq
  linarith
