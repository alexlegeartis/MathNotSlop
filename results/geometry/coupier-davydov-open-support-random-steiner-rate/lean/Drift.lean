import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
open Finset
theorem drift_tail_bound {D p : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hD : ∀ i, 0 ≤ D i) (hp : Antitone p)
    (hdec : ∀ i, a * p i ≤ D i - D (i+1)) (n : ℕ) (hn : 0 < n) :
    p n ≤ D 0 / ((n:ℝ)*a) := by
  apply (le_div_iff₀ (by positivity : 0 < (n:ℝ)*a)).mpr
  calc
    _ = ∑ _i ∈ range n, a * p n := by simp <;> ring
    _ ≤ ∑ i ∈ range n, (D i - D (i+1)) := by
      exact sum_le_sum fun i hi =>
        (mul_le_mul_of_nonneg_left (hp (mem_range.mp hi).le) ha.le).trans (hdec i)
    _ = D 0 - D n := by
      clear hn
      induction n with
      | zero => simp
      | succ k ih => rw [sum_range_succ, ih]; ring
    _ ≤ D 0 := sub_le_self _ (hD n)
