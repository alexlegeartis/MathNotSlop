import FixedRep
import Atom
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open Complex MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace WAT
noncomputable section

theorem support_restrict {μ:Measure ℝ} (h:μ anglesᶜ=0) : μ.restrict angles=μ := by
  apply Measure.restrict_eq_self_of_ae_mem
  exact ae_iff.2 h

theorem integrable_compact_real {μ:Measure ℝ} [IsFiniteMeasure μ] {f:ℝ→ℝ} (hf:ContinuousOn f angles) (h:μ anglesᶜ=0) : Integrable f μ := by
  have H := hf.integrableOn_compact (μ:=μ) angles_compact
  unfold IntegrableOn at H; simpa [support_restrict h] using H

theorem kernel_log_cont {z:ℂ} (hz:z∈disk) : Continuous (fun s:ℝ => Complex.log (kernel z s)) := by
  apply continuous_iff_continuousAt.2
  intro s
  have hu : kernel z s∈Complex.slitPlane := Or.inl (kernel_pos_re hz s)
  have hc : Continuous (kernel z) := by unfold kernel; exact continuous_const.sub (continuous_const.mul (cis_cont.comp continuous_neg))
  exact (continuousAt_clog hu).comp hc.continuousAt

theorem kernel_log_integrable {μ:Measure ℝ} [IsFiniteMeasure μ] (hs:μ anglesᶜ=0) {z:ℂ} (hz:z∈disk) :
    Integrable (fun s=>Complex.log (kernel z s)) μ := by
  have H := (kernel_log_cont hz).continuousOn.integrableOn_compact (μ:=μ) angles_compact
  unfold IntegrableOn at H; simpa [support_restrict hs] using H

theorem log_real_integrable {μ:Measure ℝ} [IsFiniteMeasure μ] (hs:μ anglesᶜ=0) {z:ℂ} (hz:z∈disk) :
    Integrable (fun s=>Real.log ‖kernel z s‖) μ := by
  have H := (kernel_log_integrable hs hz).re
  change Integrable (fun s=>Complex.re (Complex.log (kernel z s))) μ at H
  simpa only [Complex.log_re] using H

theorem log_norm_formula {a:ℂ→ℂ} {μ:Measure ℝ} (h:LogRep a μ) {z:ℂ} (hz:z∈disk) :
    ‖a z‖=‖deriv a 0‖*‖z‖*Real.exp (-(∫ s,Real.log ‖kernel z s‖ ∂μ)) := by
  letI : IsProbabilityMeasure μ := h.1
  have hi := kernel_log_integrable h.2.1 hz
  have H := congrArg norm (h.2.2.1 z hz)
  rw [norm_mul,norm_mul,Complex.norm_exp,Complex.neg_re] at H
  have HR := integral_re hi
  change (∫ s,Complex.re (Complex.log (kernel z s)) ∂μ)=Complex.re (∫ s,Complex.log (kernel z s) ∂μ) at HR
  rw [←HR] at H
  simpa only [Complex.log_re] using H

theorem logarithm_lower {a:ℂ→ℂ} {μ:Measure ℝ} (h:LogRep a μ) (hc:deriv a 0≠0) (hb:∀z∈disk, a z∈disk) (n:ℕ) (t:ℝ) :
    -(Real.log (2/‖deriv a 0‖))≤∫ s, Real.log ‖kernel (w n t) s‖ ∂μ := by
  let c:=‖deriv a 0‖
  let I:=∫ s, Real.log ‖kernel (w n t) s‖ ∂μ
  have hp : 0<c := norm_pos_iff.2 hc
  have hnorm := disk_mem.1 (hb _ (w_disk n t))
  rw [log_norm_formula h (w_disk n t),w_norm] at hnorm
  change c*r n*Real.exp (-I)<1 at hnorm
  have hmul : c/2*Real.exp (-I)≤1 := (mul_le_mul_of_nonneg_right (show c/2≤c*r n from by linarith [mul_le_mul_of_nonneg_left (r_ge_half n) hp.le]) (Real.exp_pos _).le).trans hnorm.le
  have hh : Real.exp (-I)≤2/c := by
    apply (le_div_iff₀ hp).2
    linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hh
  rw [Real.log_exp] at hlog
  linarith

theorem atomless {a:ℂ→ℂ} {μ:Measure ℝ} (h:LogRep a μ) (hc:deriv a 0≠0) (hb:∀z∈disk,a z∈disk) : NullSingletonClass μ := by
  letI : IsProbabilityMeasure μ := h.1
  constructor
  intro t
  by_contra hn
  have hp : 0<(μ {t}).toReal := ENNReal.toReal_pos hn (measure_ne_top μ _)
  have hupper (n:ℕ) : (∫ s,Real.log ‖kernel (w n t) s‖ ∂μ) ≤
      (μ {t}).toReal*Real.log (1-r n)+(1-(μ {t}).toReal)*Real.log 2 := by
    apply AtomBound.estimate (log_real_integrable h.2.1 (w_disk n t)) (r n) t
    · intro s
      exact Real.log_le_log (norm_pos_iff.2 (kernel_nonzero (w_disk n t) s)) (kernel_norm_le (w_disk n t) s)
    · rw [kernel_same,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr (r_lt_one n))]
  have ht0 : Tendsto (fun n=>1-r n) atTop (𝓝 (0:ℝ)) := by
    have H := (tendsto_const_nhds (x:=(1:ℝ))).sub r_lim
    simpa using H
  have ht : Tendsto (fun n=>1-r n) atTop (𝓝[>] (0:ℝ)) := tendsto_nhdsWithin_iff.2 ⟨ht0,Eventually.of_forall (fun n=>sub_pos.mpr (r_lt_one n))⟩
  have hl := Real.tendsto_log_nhdsGT_zero.comp ht
  have he := hl.eventually_lt_atBot ((-(Real.log (2/‖deriv a 0‖))-(1-(μ {t}).toReal)*Real.log 2)/(μ {t}).toReal)
  obtain ⟨n,hn'⟩ := he.exists
  change Real.log (1-r n) < _ at hn'
  have H := (lt_div_iff₀ hp).1 hn'
  linarith [logarithm_lower h hc hb n t,hupper n]

end
end WAT
