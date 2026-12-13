import BarrierCutoff
open Filter Topology
namespace OSP.Erdos413

noncomputable def lowerIndex (ε : ℝ) (L : ℝ) : ℕ := ⌊ε*L⌋₊ ^ 4

theorem lowerIndex_atTop {ε : ℝ} (hε : 0<ε) :
    Tendsto (lowerIndex ε) atTop atTop := by
  have H := tendsto_nat_floor_atTop.comp (Tendsto.const_mul_atTop hε tendsto_id)
  apply tendsto_atTop_mono' _ _ H
  exact Eventually.of_forall fun L => by
    change ⌊ε*L⌋₊ ≤ ⌊ε*L⌋₊ ^ 4
    exact Nat.le_self_pow (n := 4) (by decide) ⌊ε*L⌋₊

theorem lowerIndex_double_log_ratio {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun L => scaleL (lowerIndex ε L)/L) atTop (𝓝 0) := by
  have hc := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (4*Real.log ε)
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (4:ℝ)
  have H := hc.add hl
  simp only [mul_zero,add_zero] at H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H ?_ ?_
  · obtain ⟨K,hK⟩ := exists_nat_gt (Real.exp 1)
    filter_upwards [eventually_gt_atTop (0:ℝ), (lowerIndex_atTop hε).eventually_ge_atTop K] with L hL hN
    have hg : Real.exp 1 < (lowerIndex ε L:ℝ) :=
      hK.trans_le (by exact_mod_cast hN)
    have hpos : (0:ℝ) < (lowerIndex ε L:ℝ) := (Real.exp_pos _).trans hg
    exact div_nonneg (Real.log_nonneg ((Real.le_log_iff_exp_le hpos).mpr hg.le)) hL.le
  · filter_upwards [eventually_gt_atTop (0:ℝ), (lowerIndex_atTop hε).eventually_ge_atTop 4] with L hL hN
    have hpos : (0:ℝ)<(lowerIndex ε L:ℝ) := by positivity
    have hbig : 1<(lowerIndex ε L:ℝ) := by exact_mod_cast (show 1<lowerIndex ε L by omega)
    have hlog := Real.log_pos hbig
    have hfloor : (⌊ε*L⌋₊:ℝ) ≤ ε*L := Nat.floor_le (mul_nonneg hε.le hL.le)
    have hfloorP : (0:ℝ)<(⌊ε*L⌋₊:ℝ) := by
      by_contra! h
      have hh : ⌊ε*L⌋₊ = 0 := by exact_mod_cast (le_antisymm h (by positivity))
      simp [lowerIndex,hh] at hN
    have hu := Real.log_le_log hfloorP hfloor
    rw [Real.log_mul hε.ne' hL.ne'] at hu
    have he : Real.log (lowerIndex ε L:ℝ) = 4*Real.log (⌊ε*L⌋₊:ℝ) := by
      rw [lowerIndex,Nat.cast_pow,Real.log_pow]
      norm_num
    have H' : Real.log (Real.log (lowerIndex ε L:ℝ)) ≤ 4*Real.log ε+4*Real.log L := by
      linarith only [Real.log_le_sub_one_of_pos hlog,he,hu]
    change Real.log (Real.log (lowerIndex ε L:ℝ))/L ≤ 4*Real.log ε*L⁻¹ + 4*(Real.log L/L)
    rw [← div_eq_mul_inv, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right H' hL.le

theorem actual_prime_harmonic_mertens {ε C : ℝ} (hε : 0<ε) (hC : 0<C)
    (hm : PrimeHarmonicMertens) :
    Tendsto (fun x : ℕ => (primeHarm (upperIndex C (scaleL x))-
      primeHarm (lowerIndex ε (scaleL x)))/scaleL x) atTop (𝓝 1) :=
  moving_prime_harmonic_mertens _ _
    ((lowerIndex_atTop hε).comp scaleL_atTop)
    ((upperIndex_atTop hC).comp scaleL_atTop)
    ((lowerIndex_double_log_ratio hε).comp scaleL_atTop)
    ((upperIndex_double_log_ratio hC).comp scaleL_atTop) hm

#print axioms actual_prime_harmonic_mertens
end OSP.Erdos413
