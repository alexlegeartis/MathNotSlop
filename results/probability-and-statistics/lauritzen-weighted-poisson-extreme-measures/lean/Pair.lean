import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
namespace LastPair
open Real
theorem pair (x y : ℝ) :
    1 - cos (x-y) ≤ 2*((1-cos x)+(1-cos y)) := by
  rw [cos_sub]
  nlinarith [sin_sq_add_cos_sq x, sin_sq_add_cos_sq y,
    sq_nonneg (sin x + sin y), sq_nonneg (cos x + cos y - 2)]

theorem pair_scaled (n u w c : ℝ) (hw : 0 ≤ w)
    (hu : c*u^2 ≤ 1 - cos u) :
    c/2*w*u^2 ≤ w*((1-cos (n*u))+(1-cos ((n-1)*u))) := by
  have h := pair (n*u) ((n-1)*u)
  rw [show n*u - (n-1)*u = u by ring] at h
  nlinarith [mul_le_mul_of_nonneg_left (hu.trans h) hw]
end LastPair
