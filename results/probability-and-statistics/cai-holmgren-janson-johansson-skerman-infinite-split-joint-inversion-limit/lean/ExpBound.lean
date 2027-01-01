import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

theorem exp_quad_global (x : ℝ) :
    Real.exp x ≤ 1 + x + x^2 * Real.exp |x| := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have h1 : Real.exp x ≤ 1 + x * Real.exp x := by linarith
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    linarith [mul_le_mul_of_nonneg_left h1 hx]
  · have h2 := mul_le_mul_of_nonpos_left (Real.add_one_le_exp x) hx
    have h3 := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr (abs_nonneg x)) (sq_nonneg x)
    linarith
