import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter
open scoped Topology
namespace HardySupport
theorem laplace {z : ℂ} (hz : z.re < 0) :
    IntegrableOn (fun t : ℝ => (t:ℂ)*Complex.exp (z*t)) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, (t:ℂ)*Complex.exp (z*t)) = 1/z^2 := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  let b := -z.re/2
  have hb : 0 < b := by unfold b; linarith
  have bound (t : ℝ) (ht : 0 ≤ t) :
      ‖(t:ℂ)*Complex.exp (z*t)‖ ≤ b⁻¹ * Real.exp (-b*t) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, Complex.norm_exp,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have h : b*t ≤ Real.exp (b*t) := by linarith [Real.add_one_le_exp (b*t)]
    rw [← div_eq_inv_mul, le_div_iff₀ hb, mul_right_comm, mul_comm t b]
    apply (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans
    rw [← Real.exp_add, show b*t+z.re*t = -b*t by unfold b; ring]
  have hi : IntegrableOn (fun t : ℝ => (t:ℂ)*Complex.exp (z*t)) (Ioi 0) := by
    apply Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).const_mul b⁻¹)
    · exact (by fun_prop : Continuous (fun t : ℝ => (t:ℂ)*Complex.exp (z*t))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact bound t (le_of_lt ht)
  refine ⟨hi, ?_⟩
  have ht : Tendsto (fun t : ℝ => (t:ℂ)*Complex.exp (z*t)) atTop (𝓝 0) := by
    have hl : Tendsto (fun t : ℝ => Real.exp (-b*t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hb) tendsto_id)
    apply squeeze_zero_norm' _ (show Tendsto (fun t : ℝ => b⁻¹ * Real.exp (-b*t)) atTop (𝓝 0) by
      simpa using hl.const_mul b⁻¹)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t h using bound t h
  have he : Tendsto (fun t : ℝ => Complex.exp (z*t)) atTop (𝓝 0) := by
    simpa [Complex.tendsto_exp_nhds_zero_iff] using tendsto_const_nhds.neg_mul_atTop hz tendsto_id
  let F : ℝ → ℂ := fun t => (z*((t:ℂ)*Complex.exp (z*t))-Complex.exp (z*t))/z^2
  have hd (t : ℝ) : HasDerivAt F ((t:ℂ)*Complex.exp (z*t)) t := by
    have dt : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 t := by
      simpa using (hasDerivAt_id' (t:ℂ)).comp_ofReal
    have de := (dt.const_mul z).cexp
    convert! (((dt.mul de).const_mul z).sub de).div_const (z^2) using 1
    all_goals first | rfl | (field_simp; ring)
  have hl : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (((ht.const_mul z).sub he).div_const (z^2))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) hi hl]
  simp [F]
  <;> ring
end HardySupport
