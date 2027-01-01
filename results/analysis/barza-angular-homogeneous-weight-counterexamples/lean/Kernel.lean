import Base
import Mathlib.Tactic.FieldSimp
namespace Barza
noncomputable section

lemma rect_kernel {x y b z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hb : 0 < b) (hz : 0 < z) :
    (min x (y / z^(-1/b)))^b = x^b * min 1 (z / (x/y)^b) := by
  have hp : 0 < y / z^(-1/b) := by positivity
  have he : (z^(-1/b))^b = z⁻¹ := by
    rw [← Real.rpow_mul hz.le, div_mul_cancel₀ _ hb.ne', Real.rpow_neg hz.le, Real.rpow_one]
  have hmin : (min x (y / z^(-1/b)))^b = min (x^b) ((y / z^(-1/b))^b) := by
    rcases le_total x (y / z^(-1/b)) with h|h
    · rw [min_eq_left h, min_eq_left (Real.rpow_le_rpow hx.le h hb.le)]
    · rw [min_eq_right h, min_eq_right (Real.rpow_le_rpow hp.le h hb.le)]
  rw [hmin, Real.div_rpow hy.le (by positivity) b, he, div_inv_eq_mul,
    mul_min_of_nonneg _ _ (Real.rpow_nonneg hx.le b), mul_one, Real.div_rpow hx.le hy.le]
  have hxp := Real.rpow_pos_of_pos hx b
  have hyp := Real.rpow_pos_of_pos hy b
  congr 1
  field_simp

lemma realize_kernel {b s z : ℝ} (hb : 0 < b) (hs : 0 < s) (hz : 0 < z) :
    (min (1:ℝ) (s^(-1/b) / z^(-1/b)))^b = min 1 (z/s) := by
  rw [rect_kernel zero_lt_one (Real.rpow_pos_of_pos hs _) hb hz, Real.one_rpow, one_mul,
    one_div, Real.inv_rpow (by positivity), ← Real.rpow_mul hs.le,
    div_mul_cancel₀ _ hb.ne', Real.rpow_neg hs.le, Real.rpow_one, inv_inv]
end
end Barza
