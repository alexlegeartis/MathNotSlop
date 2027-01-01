import Mathlib.Tactic
open Finset
namespace Readdy
lemma shift_bound (u : ℕ → ℝ) (r : ℝ) (N : ℕ)
    (ht : 0 < u N) (hs : ∀ i < N, r * u (i+1) ≤ u i) :
    (r-1) * (∑ i ∈ range (N+1), (i:ℝ)*u i) < ∑ i ∈ range (N+1), u i := by
  have h : (∑ i ∈ range N, r * (((i:ℝ)+1)*u (i+1))) ≤
      ∑ i ∈ range N, ((i:ℝ)*u i + u i) := by
    refine sum_le_sum fun i hi => ?_
    nlinarith [mul_le_mul_of_nonneg_left (hs i (mem_range.mp hi)) (show (0:ℝ) ≤ i+1 by positivity)]
  rw [← mul_sum, sum_add_distrib] at h
  have he := sum_range_succ' (fun i => (i:ℝ)*u i) N
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_mul,add_zero] at he
  rw [← he] at h
  rw [sum_range_succ] at h
  rw [sum_range_succ, sum_range_succ]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) ht.le]
end Readdy
