import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Filter Topology
namespace AK
variable {s m V : ℕ → ℝ} {q : ℝ}
lemma fit_from_log {d : ℕ} (hd : 1 ≤ d) (hs : Tendsto s atTop atTop)
    (h : Tendsto (fun n => m n / Real.log (s n ^ d)) atTop (𝓝 q)) :
    Tendsto (fun n => m n / s n) atTop (𝓝 0) ∧
    ∀ a : ℝ, 0 < a → ∀ᶠ n in atTop, 2*a*m n ≤ s n := by
  have H : Tendsto (fun n => Real.log (s n ^ d)/s n) atTop (𝓝 0) := by
    have H' : Tendsto (fun n => Real.log (s n)/s n) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hs
    simpa only [Real.log_pow,mul_div_assoc,mul_zero] using H'.const_mul (d:ℝ)
  have L : Tendsto (fun n => m n / s n) atTop (𝓝 0) := by
    have HH := h.mul H
    rw [mul_zero] at HH
    refine HH.congr' ?_
    filter_upwards [hs.eventually (eventually_gt_atTop 1)] with n hn
    have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d from hd)
    have hn' : 0 < Real.log (s n ^ d) := by rw [Real.log_pow]; exact mul_pos hd' (Real.log_pos hn)
    change m n / Real.log (s n ^ d) * (Real.log (s n ^ d) / s n) = _
    rw [← mul_div_assoc,div_mul_cancel₀ _ hn'.ne']
  refine ⟨L,?_⟩
  intro a ha
  have H' : Tendsto (fun n => (2*a) * (m n / s n)) atTop (𝓝 0) := by
    simpa using L.const_mul (2*a)
  filter_upwards [H'.eventually_lt_const zero_lt_one,hs.eventually (eventually_gt_atTop 0)] with n hn hp
  rw [← mul_div_assoc,div_lt_iff₀ hp,one_mul] at hn
  exact hn.le

lemma log_ratio_zero (hv : Tendsto V atTop atTop) (hm : ∀ᶠ n in atTop, 0 < m n)
    (h : Tendsto (fun n => m n / Real.log (V n)) atTop (𝓝 0)) :
    Tendsto (fun n => Real.log (V n) / m n) atTop atTop := by
  have H : Tendsto (fun n => m n / Real.log (V n)) atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h,?_⟩
    filter_upwards [hm,hv.eventually (eventually_gt_atTop 1)] with n hn hp
    exact div_pos hn (Real.log_pos hp)
  simpa only [Function.comp_def,inv_div] using tendsto_inv_nhdsGT_zero.comp H
end AK
