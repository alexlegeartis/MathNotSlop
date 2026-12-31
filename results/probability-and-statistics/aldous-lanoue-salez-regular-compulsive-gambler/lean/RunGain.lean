import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace RunGain
open Finset
-- a = (1 + q_l)/2, b = (1 + q_(l+1))/2. No infinite sums needed.
theorem clock_sum (a c : ℝ) (ha : c * (1 - a) = 1) (m : ℕ) :
    ∑ j ∈ range m, a ^ j = c * (1 - a ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, pow_succ]
    calc
      _ = c * (1 - a ^ m) + (c * (1 - a)) * a ^ m := by rw [ha, one_mul]
      _ = _ := by ring

theorem gain (a b c w : ℝ) (ha : c * (1 - a) = 1)
    (hb : (c + 2) * (1 - b) = 1) (m : ℕ) :
    w / 2 * ((∑ j ∈ range m, b ^ j) - ∑ j ∈ range m, a ^ j) =
      w - w / 2 * ((c + 2) * b ^ m - c * a ^ m) := by
  rw [clock_sum b _ hb, clock_sum a _ ha]
  ring
end RunGain
