import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace BKV
open Real
lemma fourth_root_eq {x : ℝ} (hx : 0 ≤ x) :
    x ^ (1/4:ℝ) = √(√x) := by
  rw [sqrt_eq_rpow, sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

lemma quarter_scale {n : ℝ} (hn : 0 ≤ n) (h : ℝ) :
    n ^ (1/4:ℝ) * (2 * √h) = 2 * √(√n * h) := by
  rw [fourth_root_eq hn, Real.sqrt_mul (Real.sqrt_nonneg n)]
  ring

lemma limit_gap {g : ℝ} (hg : 0 < g) (z : ℝ) :
    2 * √(max 0 (√3 * g^2 * z)) = 2 * (3:ℝ)^(1/4:ℝ) * g * √(max 0 z) := by
  have hp : 0 ≤ √3 * g^2 := by positivity
  have hh : max 0 (√3*g^2*z) = √3*g^2*max 0 z := by
    rcases le_total z 0 with hz|hz
    · rw [max_eq_left hz,mul_zero,max_eq_left (mul_nonpos_of_nonneg_of_nonpos hp hz)]
    · rw [max_eq_right hz,max_eq_right (mul_nonneg hp hz)]
  rw [hh, Real.sqrt_mul hp, Real.sqrt_mul (Real.sqrt_nonneg 3),
    Real.sqrt_sq hg.le, fourth_root_eq (by norm_num : (0:ℝ) ≤ 3)]
  ring
end BKV
