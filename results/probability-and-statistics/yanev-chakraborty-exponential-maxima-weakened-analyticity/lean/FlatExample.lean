import Examples
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Maxima

theorem flat_not_right_analytic {h : ℝ→ℝ} (hpos : ∀ t, 0<t → 0<h t)
    (flat : ∀ k : ℕ, SmallAt h k) : NoRightAnalytic h := by
  intro u B hB hu he
  have hn : ¬∀ᶠ t in 𝓝 (0:ℝ), u t=0 := by
    intro hz
    obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp hz
    let x := min δ B / 2
    have hx : 0<x := by dsimp [x]; positivity
    have hm : 0<min δ B := by positivity
    have hxl : x < min δ B := by dsimp [x]; linarith
    have hball : x∈Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hx]
      exact hxl.trans_le (min_le_left _ _)
    have hzero := hh hball
    have he' := he x ⟨hx.le,(hxl.trans_le (min_le_right _ _)).le⟩
    exact (hpos x hx).ne' (he'.trans hzero)
  obtain ⟨j,v,hv,hv0,hfactor⟩ := hu.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  let e := |v 0|/4
  have he0 : 0<e := by exact div_pos (abs_pos.mpr hv0) (by norm_num)
  have hevent : ∀ᶠ x in 𝓝 (0:ℝ), e < |v x| := by
    apply hv.continuousAt.abs.eventually
    apply Ioi_mem_nhds
    dsimp [e]; linarith [abs_pos.mpr hv0]
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp (hfactor.and hevent)
  obtain ⟨s,hs,hsmall⟩ := flat j e he0
  let x := min (min δ B) s / 2
  have hx : 0<x := by dsimp [x]; positivity
  have hm : 0<min (min δ B) s := by positivity
  have hxl : x<min (min δ B) s := by dsimp [x]; linarith
  have hball : x∈Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hx]
    exact hxl.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have he' := he x ⟨hx.le,(hxl.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le⟩
  have hf := hh hball
  have hs' := hsmall x hx (hxl.trans_le (min_le_right _ _))
  change |h x| ≤ e*x^j at hs'
  rw [he',hf.1,sub_zero,smul_eq_mul,abs_mul,abs_of_nonneg (pow_nonneg hx.le _)] at hs'
  have hu' := (mul_le_mul_iff_right₀ (pow_pos hx j)).mp (show x^j*|v x| ≤ x^j*e by simpa [mul_comm] using hs')
  exact (not_le_of_gt hf.2) hu'

theorem glue_jets (j : ℕ) : iteratedDeriv j expNegInvGlue 0=0 := by
  have he := iteratedDerivWithin_congr (n:=j)
    (f:=expNegInvGlue) (g:=fun _ : ℝ => (0:ℝ)) (s:=Iic 0)
    (fun t ht=>expNegInvGlue.zero_of_nonpos ht) (show (0:ℝ)∈Iic 0 by simp)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic 0)
    (expNegInvGlue.contDiff.contDiffAt) (show (0:ℝ)∈Iic 0 by simp)] at he
  simpa using he

theorem glue_small (j : ℕ) : SmallAt expNegInvGlue j := by
  have hf : ContDiffOn ℝ j expNegInvGlue (Icc 0 1) := expNegInvGlue.contDiff.contDiffOn
  have he := taylor_small zero_lt_one hf
  have hp (x : ℝ) : poly expNegInvGlue (Icc 0 1) j x=0 := by
    unfold poly
    apply Finset.sum_eq_zero
    intro i hi
    have hh := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (expNegInvGlue.contDiff.contDiffAt : ContDiffAt ℝ i expNegInvGlue 0)
      (show (0:ℝ)∈Icc 0 1 by norm_num)
    simp [coeff,hh,glue_jets]
  simpa only [hp,sub_zero] using he

theorem glue_deriv_zero : HasDerivAt expNegInvGlue 0 0 := by
  have hh : DifferentiableAt ℝ expNegInvGlue 0 :=
    (expNegInvGlue.contDiff : ContDiff ℝ 1 expNegInvGlue).differentiable (by norm_num) 0
  have h := hh.hasDerivAt
  have hz : deriv expNegInvGlue 0=0 := by simpa using glue_jets 1
  rw [hz] at h
  exact h

theorem flat_witness (K : ℕ) :
    Pdf (unitDensity expNegInvGlue) ∧ 0<unitDensity expNegInvGlue 0 ∧
    ContDiffOn ℝ K (unitDensity expNegInvGlue) (Icc 0 1) ∧
    OneSign (unitDensity expNegInvGlue)
      (expo (unitDensity expNegInvGlue 0) (slope (unitDensity expNegInvGlue) 1)) 1 ∧
    NoRightAnalytic (unitDensity expNegInvGlue) := by
  have hc : Continuous expNegInvGlue := (expNegInvGlue.contDiff : ContDiff ℝ 1 expNegInvGlue).continuous
  have hn : ∀ t∈Icc (0:ℝ) 1,0≤expNegInvGlue t := fun t _ => expNegInvGlue.nonneg t
  exact ⟨unit_pdf hc hn,by rw [unit_value expNegInvGlue.zero]; exact normConst_pos hc hn,
    unit_smooth expNegInvGlue.contDiff,unit_sign hc expNegInvGlue.zero glue_deriv_zero hn,
    unit_nonanalytic hc hn (flat_not_right_analytic (fun t ht=>expNegInvGlue.pos_of_pos ht) glue_small)⟩

end Maxima
