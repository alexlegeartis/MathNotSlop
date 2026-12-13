import BarrierMertensWindow
import FloorLimits
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
open Filter Topology
namespace OSP.Erdos413

noncomputable def upperLog (C : ℝ) (L : ℝ) := Real.exp L / (C * L^2)
noncomputable def upperIndex (C : ℝ) (L : ℝ) : ℕ := ⌊Real.exp (upperLog C L)⌋₊

theorem upperLog_atTop {C : ℝ} (hC : 0<C) :
    Tendsto (upperLog C) atTop atTop := by
  convert (Real.tendsto_exp_div_pow_atTop 2).atTop_div_const hC using 1
  funext L
  rw [upperLog, div_div, mul_comm]

theorem upperIndex_atTop {C : ℝ} (hC : 0<C) :
    Tendsto (upperIndex C) atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp (upperLog_atTop hC))

theorem log_upperLog_ratio {C : ℝ} (hC : 0<C) :
    Tendsto (fun L => Real.log (upperLog C L)/L) atTop (𝓝 1) := by
  have hc := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (Real.log C)
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub hc |>.sub (hl.const_mul 2)
  simp only [mul_zero,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  change 1 - Real.log C * L⁻¹ - 2 * (Real.log L / L) = _
  rw [upperLog,Real.log_div (Real.exp_ne_zero _) (mul_ne_zero hC.ne' (pow_ne_zero _ hL.ne')),
      Real.log_exp,Real.log_mul hC.ne' (pow_ne_zero _ hL.ne'),Real.log_pow]
  push_cast
  field_simp
  <;> ring

theorem upperIndex_double_log_ratio {C : ℝ} (hC : 0<C) :
    Tendsto (fun L => scaleL (upperIndex C L)/L) atTop (𝓝 1) := by
  have hG := upperLog_atTop hC
  have he : Tendsto (fun L => Real.log (upperIndex C L : ℝ) - upperLog C L) atTop (𝓝 0) :=
    BalancedPrimeMass.floor_exp_log_error_limit hG
  have hq := (tendsto_const_nhds (x := (1:ℝ))).add (he.mul hG.inv_tendsto_atTop)
  rw [zero_mul,add_zero] at hq
  have hq' : Tendsto (fun L => Real.log (upperIndex C L:ℝ) / upperLog C L) atTop (𝓝 1) := by
    refine hq.congr' ?_
    filter_upwards [hG.eventually_gt_atTop 0] with L hL
    change 1 + (Real.log (upperIndex C L : ℝ) - upperLog C L) * (upperLog C L)⁻¹ = _
    field_simp
    <;> ring
  have hr := (Real.continuousAt_log (show (1:ℝ) ≠ 0 by norm_num)).tendsto.comp hq'
  rw [Real.log_one] at hr
  have hf := ((log_upperLog_ratio hC).add (hr.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))))
  rw [zero_mul,add_zero] at hf
  refine hf.congr' ?_
  filter_upwards [hG.eventually_gt_atTop 0, (upperIndex_atTop hC).eventually_gt_atTop 1] with L hL hI
  have hP : (0:ℝ)<Real.log (upperIndex C L:ℝ) := Real.log_pos (by exact_mod_cast hI)
  change Real.log (upperLog C L)/L +Real.log (Real.log (upperIndex C L:ℝ)/upperLog C L)*L⁻¹ =
    Real.log (Real.log (upperIndex C L:ℝ))/L
  rw [Real.log_div hP.ne' hL.ne']
  ring

#print axioms upperIndex_double_log_ratio
end OSP.Erdos413
