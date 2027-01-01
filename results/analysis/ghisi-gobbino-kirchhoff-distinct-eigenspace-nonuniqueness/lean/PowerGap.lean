import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Real
namespace Departure
theorem power_gap (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    y^k-x^k ≤ (y^(k+2)-x^(k+2))^((k:ℝ)/(k+2)) := by
  let p := (k:ℝ)/(k+2)
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := (div_le_one (by positivity : 0 < (k:ℝ)+2)).mpr (by linarith)
  have eq (z : ℝ) (hz : 0 ≤ z) : (z^(k+2))^p = z^k := by
    rw [← Real.rpow_natCast_mul hz, show ((k+2:ℕ):ℝ)*p = (k:ℝ) by
      unfold p; push_cast; field_simp, Real.rpow_natCast]
  have h := Real.rpow_add_le_add_rpow (sub_nonneg.mpr (pow_le_pow_left₀ hx hxy (k+2)))
    (pow_nonneg hx (k+2)) hp hp'
  rw [sub_add_cancel, eq y (hx.trans hxy), eq x hx] at h
  exact sub_le_iff_le_add.mpr h
end Departure
