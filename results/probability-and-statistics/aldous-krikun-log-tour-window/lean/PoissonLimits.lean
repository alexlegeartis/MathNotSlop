import Uniform
import Fit
import RateLimit
open Set Filter Topology MeasureTheory
namespace AK
noncomputable section
variable {d : ℕ} [MeasurableSpace (Config d)]
variable (μ : Measure (Config d)) [IsProbabilityMeasure μ]
variable {K v c g : ℝ} {J : ℝ→ℝ}
variable (hPPP : PPPBasic μ) (hM : MomentData μ K v) (hd : 1≤d)
variable (hA : AKOpen μ c) (hV : VergesData μ g J)
include hPPP hM hd hV in
theorem poisson_zero {side : ℕ→ℝ} {m : ℕ→ℕ} (hside : Tendsto side atTop atTop)
    (hm : Tendsto m atTop atTop)
    (hq : Tendsto (fun n => (m n:ℝ)/Real.log (Vol d side n)) atTop (𝓝 0)) : TourLimit μ side m 0 := by
  have hfit := (fit_from_log hd hside hq).2
  have ht := log_ratio_zero (vol_tendsto hd hside) ((m_real_tendsto hm).eventually (eventually_gt_atTop 0)) hq
  exact window_zero μ hPPP hM hd hV hside hm ht hfit
include hPPP hM hd hA hV in
theorem poisson_finite {side : ℕ→ℝ} {m : ℕ→ℕ} (hside : Tendsto side atTop atTop)
    (hm : Tendsto m atTop atTop) {q a : ℝ} (hq : 0<q) (ha : a∈Ioo 0 c) (he : rate J a=1/q)
    (h : Tendsto (fun n => (m n:ℝ)/Real.log (Vol d side n)) atTop (𝓝 q)) : TourLimit μ side m a := by
  exact window_finite μ hPPP hM hd hA hV hside hm hq ha he (log_ratio_finite hq h)
    (fit_from_log hd hside h).2
include hPPP hM hd hA hV in
theorem poisson_infty (U : ℕ→ℝ→Measure (Config d)) (hU : UniformBasic U) (hS : SelectionData μ U)
    {cf : ℝ→ℝ} (hF : AKFraction U c cf) {side : ℕ→ℝ} {m : ℕ→ℕ}
    (hside : Tendsto side atTop atTop) (hm : Tendsto m atTop atTop)
    (hv : Tendsto (fun n => (m n:ℝ)/Vol d side n) atTop (𝓝 0))
    (h : Tendsto (fun n => (m n:ℝ)/Real.log (Vol d side n)) atTop atTop) : TourLimit μ side m c := by
  exact ⟨window_infty_low μ hPPP hM hd hA hV hside hm (log_ratio_infinite h),
    fun a ha => superlog_high μ U hPPP hU hS hF hd hside hm hv ha⟩
include μ hPPP hM hd hA hV in
/-- The small-q asymptotic for the uniquely determined window value. -/
theorem window_root_log (r : ℝ→ℝ) (hr : ∀ q>0,r q∈Ioo 0 c ∧ rate J (r q)=1/q) :
    Tendsto (fun q => q*Real.log (r q)) (𝓝[>] (0:ℝ)) (𝓝 (-1/(d:ℝ))) := by
  have hb := (small_rate hM.Kpos hM.vpos hd (fun a ha => rate_envelopes μ hPPP hM hd hV ha)).1
  obtain ⟨C,hC,hb'⟩ := hb
  exact (rateData μ hA hV).root_log (by exact_mod_cast (show 0<d from hd)) hr hb'
end
end AK
