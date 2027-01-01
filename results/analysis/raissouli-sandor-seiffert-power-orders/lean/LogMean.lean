import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Real
namespace Stationary
lemma deriv_numerator {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v) :
    0 < (u*log u + v*log v)/(u+v) - log ((u+v)/2) := by
  let m := (u+v)/2
  have hm : 0 < m := by unfold m; linarith
  have step (x : ℝ) (hx : 0 < x) (h : m ≠ x) :
      x*log m - x*log x < m - x := by
    have H := Real.log_lt_sub_one_of_pos (div_pos hm hx)
      (fun he => h ((div_eq_one_iff_eq hx.ne').mp he))
    rw [Real.log_div hm.ne' hx.ne'] at H
    have h' := mul_lt_mul_of_pos_left H hx
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hx.ne', mul_one] at h'
    exact h'
  have hu' := step u hu (by unfold m; intro he; apply hne; linarith)
  have hv' := step v hv (by unfold m; intro he; apply hne; linarith)
  have Hm : 2*m = u+v := by unfold m; ring
  apply sub_pos.mpr
  rw [lt_div_iff₀ (add_pos hu hv)]
  change log m * (u+v) < _
  linarith
end Stationary
