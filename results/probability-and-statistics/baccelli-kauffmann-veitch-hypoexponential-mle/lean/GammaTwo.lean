import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace BKV
open Real MeasureTheory Set
theorem gamma_two_moment {g : ℝ} (hg : 0 < g) (j : ℕ) :
    (∫ t : ℝ in Ioi 0, t^j * (g^2*t*exp (-(g*t)))) =
      ((j+1).factorial : ℝ) / g^j := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := ((j+1 : ℕ) : ℝ)+1) (by positivity) hg
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial] at h
  simp only [Real.rpow_natCast] at h
  rw [show (((j+1 : ℕ) : ℝ)+1) = ((j+2 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast] at h
  have eq : (fun t : ℝ => t^j * (g^2*t*exp (-(g*t)))) =
      fun t => g^2 * (t^(j+1)*exp (-(g*t))) := by
    funext t; ring
  rw [eq, integral_const_mul, h, div_pow, pow_add]
  field_simp
  <;> ring
end BKV
