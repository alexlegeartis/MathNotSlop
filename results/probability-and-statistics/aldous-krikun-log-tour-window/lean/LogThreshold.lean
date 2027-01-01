import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open Filter Topology
namespace AK
variable {m V b : ℕ → ℝ} {q t u : ℝ}

lemma log_ratio_finite (hq : 0 < q)
    (h : Tendsto (fun n => m n / Real.log (V n)) atTop (𝓝 q)) :
    Tendsto (fun n => Real.log (V n) / m n) atTop (𝓝 (1/q)) := by
  simpa only [one_div, inv_div] using h.inv₀ hq.ne'

lemma log_ratio_infinite (h : Tendsto (fun n => m n / Real.log (V n)) atTop atTop) :
    Tendsto (fun n => Real.log (V n) / m n) atTop (𝓝 0) := by
  simpa only [Function.comp_def, inv_div] using (tendsto_inv_atTop_zero.comp h)

lemma log_gap (hm : Tendsto m atTop atTop)
    (ht : Tendsto (fun n => Real.log (V n) / m n) atTop (𝓝 t))
    (hb : Tendsto b atTop (𝓝 u)) (hu : u < t) :
    Tendsto (fun n => Real.log (V n) - m n * b n) atTop atTop := by
  have hp : 0 < (t-u)/2 := by linarith
  refine tendsto_atTop_mono' _ ?_ (hm.atTop_mul_const hp)
  filter_upwards [hm.eventually (eventually_gt_atTop 0),
    (ht.sub hb).eventually_const_lt (show (t-u)/2 < t-u by linarith)] with n hn hh
  have H := mul_le_mul_of_nonneg_left hh.le hn.le
  change m n * ((t-u)/2) ≤ _
  rw [mul_sub, mul_div_cancel₀ _ hn.ne'] at H
  exact H
end AK
