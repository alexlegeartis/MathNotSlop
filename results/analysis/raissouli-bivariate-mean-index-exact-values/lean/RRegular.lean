import Source
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
noncomputable section
open Real Set Filter Function MeasureTheory
open scoped Topology Raissouli
namespace Raissouli

def Tratio (t:ℝ) : ℝ := if t=0 then 1 else T t/t

theorem Tratio_zero : Tratio 0=1 := by simp [Tratio]
theorem Tratio_eq {t:ℝ} (ht:t≠0) : Tratio t=T t/t := by simp [Tratio,ht]

theorem Tratio_limit : Tendsto (fun t:ℝ=>T t/t) (𝓝[≠] 0) (𝓝 1) := by
  have H := (tanh_deriv 0).tendsto_slope_zero
  simpa [Real.cosh_zero,Real.tanh_zero,div_eq_mul_inv,mul_comm] using H

theorem Tratio_cont : Continuous Tratio := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases h:t=0
  · subst t
    rw [ContinuousAt,Tratio_zero,← nhdsWithin_univ]
    rw [← Set.compl_union_self ({0}:Set ℝ),nhdsWithin_union]
    apply tendsto_sup.mpr
    constructor
    · apply Tratio_limit.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (Tratio_eq (by simpa using hx)).symm
    · have hS : ∀ᶠ x in 𝓝[{0}] (0:ℝ), Tratio x=1 := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        have he : x=0 := by simpa using hx
        simp [he,Tratio_zero]
      have he : (fun _ : ℝ=>1) =ᶠ[𝓝[{0}] (0:ℝ)] Tratio := by
        filter_upwards [hS] with x hx
        exact hx.symm
      exact tendsto_const_nhds.congr' he
  · have H := (tanh_deriv t).continuousAt.div continuous_id.continuousAt h
    apply H.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds h] with x hx
    exact Tratio_eq hx


theorem Sratio_even (x:ℝ) : Sratio (-x)=Sratio x := by
  by_cases hx:x=0
  · simp [hx]
  · rw [Sratio_eq hx,Sratio_eq (neg_ne_zero.mpr hx),Real.sinh_neg,neg_div_neg_eq]

theorem Tratio_even (x:ℝ) : Tratio (-x)=Tratio x := by
  by_cases hx:x=0
  · simp [hx]
  · rw [Tratio_eq hx,Tratio_eq (neg_ne_zero.mpr hx),Real.tanh_neg,neg_div_neg_eq]

theorem I1_cont_integral (x:ℝ) : I1 x=∫ s in (0:ℝ)..x,Sratio s := by
  unfold I1
  apply intervalIntegral.integral_congr_ae
  have H : ∀ᵐ s:ℝ ∂volume,s≠0 := by rw [ae_iff]; simp
  filter_upwards [H] with s hs _
  exact (Sratio_eq hs).symm

theorem I2_cont_integral (x:ℝ) : I2 x=∫ s in (0:ℝ)..x,Tratio s := by
  unfold I2
  apply intervalIntegral.integral_congr_ae
  have H : ∀ᵐ s:ℝ ∂volume,s≠0 := by rw [ae_iff]; simp
  filter_upwards [H] with s hs _
  exact (Tratio_eq hs).symm

theorem I1_derivative (x:ℝ) : HasDerivAt I1 (Sratio x) x := by
  have H := (Sratio_cont.integral_hasStrictDerivAt 0 x).hasDerivAt
  have he : I1=(fun y:ℝ=>∫ s in (0:ℝ)..y,Sratio s) := funext I1_cont_integral
  rwa [← he] at H

theorem I2_derivative (x:ℝ) : HasDerivAt I2 (Tratio x) x := by
  have H := (Tratio_cont.integral_hasStrictDerivAt 0 x).hasDerivAt
  have he : I2=(fun y:ℝ=>∫ s in (0:ℝ)..y,Tratio s) := funext I2_cont_integral
  rwa [← he] at H

theorem genR1_eq {x:ℝ} (hx:0<x) : (x-1)/R1 x 1= -I1 (-Real.log x) := by
  unfold R1
  by_cases he:x=1
  · subst x
    simp [I1]
  · rw [if_neg he,div_div_eq_mul_div,Real.log_div (by norm_num) hx.ne',Real.log_one,zero_sub]
    field_simp [sub_ne_zero.mpr he,sub_ne_zero.mpr (Ne.symm he)]
    <;> ring

theorem genR2_eq {x:ℝ} (hx:0<x) : (x-1)/R2 x 1= -I2 (-Real.log x) := by
  unfold R2
  by_cases he:x=1
  · subst x
    simp [I2]
  · rw [if_neg he,div_div_eq_mul_div,Real.log_div (by norm_num) hx.ne',Real.log_one,zero_sub]
    field_simp [sub_ne_zero.mpr he,sub_ne_zero.mpr (Ne.symm he)]
    <;> ring

theorem genR1_derivative {x:ℝ} (hx:0<x) :
    HasDerivAt (fun y:ℝ=>(y-1)/R1 y 1) (Sratio (Real.log x)/x) x := by
  have H := ((I1_derivative (-Real.log x)).comp x ((Real.hasDerivAt_log hx.ne').neg)).neg
  have H' : HasDerivAt (fun y:ℝ=> -I1 (-Real.log y)) (Sratio (Real.log x)/x) x := by
    convert H using 1 <;> try rfl
    rw [Sratio_even]
    ring
  apply H'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact genR1_eq hy

theorem genR2_derivative {x:ℝ} (hx:0<x) :
    HasDerivAt (fun y:ℝ=>(y-1)/R2 y 1) (Tratio (Real.log x)/x) x := by
  have H := ((I2_derivative (-Real.log x)).comp x ((Real.hasDerivAt_log hx.ne').neg)).neg
  have H' : HasDerivAt (fun y:ℝ=> -I2 (-Real.log y)) (Tratio (Real.log x)/x) x := by
    convert H using 1 <;> try rfl
    rw [Tratio_even]
    ring
  apply H'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact genR2_eq hy

theorem R1_reg_direct (t:ℝ) : reg R1 t=Sratio t := by
  unfold reg
  rw [(genR1_derivative (Real.exp_pos t)).deriv,Real.log_exp]
  field_simp [Real.exp_ne_zero t]

theorem R2_reg_direct (t:ℝ) : reg R2 t=FR2 t := by
  unfold reg
  rw [(genR2_derivative (Real.exp_pos t)).deriv,Real.log_exp]
  change Real.exp t*(Tratio t/Real.exp t)=FR2 t
  have H : Tratio t=FR2 t := rfl
  rw [← H]
  field_simp [Real.exp_ne_zero t]

end Raissouli
