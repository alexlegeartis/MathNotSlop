import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
namespace Pales
lemma penalty_left {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v ≤ 1) :
    u*v/(u+v) ≤ u*(1-u) := by
  rcases (add_nonneg hu hv).eq_or_lt with e|e
  · rw [← e,div_zero]
    exact mul_nonneg hu (by linarith)
  apply (div_le_iff₀ e).mpr
  nlinarith only [mul_nonneg (sq_nonneg u) (show 0 ≤ 1-u-v by linarith)]
lemma penalty_right {u v : ℝ} (hu : u ≤ 1) (hv : v ≤ 1) (h : 1 ≤ u+v) :
    (1-u)*(1-v)/(2-u-v) ≤ u*(1-u) := by
  have H := penalty_left (sub_nonneg.mpr hu) (sub_nonneg.mpr hv) (by linarith)
  rw [sub_sub_cancel,mul_comm (1-u) u,show 1-u+(1-v) = 2-u-v by linarith] at H
  exact H
end Pales
