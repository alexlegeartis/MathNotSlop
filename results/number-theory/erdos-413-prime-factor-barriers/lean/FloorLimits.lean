import RealScales
open Filter Topology
namespace BalancedPrimeMass

theorem floor_ratio_limit :
    Tendsto (fun a : ℝ => (⌊a⌋₊:ℝ)/a) atTop (𝓝 1) := by
  have hm : Tendsto (fun a : ℝ => 1-1/a) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
    simpa only [sub_zero,one_div] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hm tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
    have h := Nat.lt_floor_add_one a
    have he : 1-1/a = (a-1)/a := by field_simp
    rw [he]
    exact div_le_div_of_nonneg_right (by linarith only [h]) ha.le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
    exact (div_le_iff₀ ha).mpr (by simpa using Nat.floor_le ha.le)

theorem floor_log_error_limit :
    Tendsto (fun a : ℝ => Real.log (⌊a⌋₊:ℝ)-Real.log a) atTop (𝓝 0) := by
  have h := (Real.continuousAt_log (show (1:ℝ) ≠ 0 by norm_num)).tendsto.comp floor_ratio_limit
  rw [Real.log_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℝ)] with a ha
  have hf : (0:ℝ)<⌊a⌋₊ := by
    have h := Nat.lt_floor_add_one a
    linarith
  have ha' : 0<a := by linarith
  exact Real.log_div hf.ne' ha'.ne'

theorem floor_exp_log_error_limit {g : ℝ → ℝ} (hg : Tendsto g atTop atTop) :
    Tendsto (fun L : ℝ => Real.log (⌊Real.exp (g L)⌋₊:ℝ)-g L) atTop (𝓝 0) := by
  simpa only [Function.comp_def,Real.log_exp] using
    floor_log_error_limit.comp (Real.tendsto_exp_atTop.comp hg)

#print axioms floor_ratio_limit
#print axioms floor_exp_log_error_limit
end BalancedPrimeMass
