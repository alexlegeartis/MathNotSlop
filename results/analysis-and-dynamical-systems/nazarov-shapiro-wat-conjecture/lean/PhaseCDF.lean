import Core
import Angle
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Complex MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace WAT
noncomputable section

def cdf (μ:Measure ℝ) (t:ℝ) : ℝ := (μ (Iic t)).toReal

def θ (μ:Measure ℝ) (c:ℂ) (t:ℝ) : ℝ := Complex.arg c+t/2+(∫ s:ℝ,s ∂μ)/2-Real.pi/2+Real.pi*cdf μ t

def θn (μ:Measure ℝ) (c:ℂ) (n:ℕ) (t:ℝ) : ℝ := Complex.arg c+t-∫ s, Complex.arg (kernel (w n t) s) ∂μ

def argLimit (t s:ℝ) : ℝ := (t-s)/2+Real.pi/2-(Iic t).indicator (fun _=>Real.pi) s

theorem cdf_diff {μ:Measure ℝ} [IsFiniteMeasure μ] {u v:ℝ} (huv:u≤v) : cdf μ v-cdf μ u=(μ (Ioc u v)).toReal := by
  have he : μ (Iic v)=μ (Iic u)+μ (Ioc u v) := by rw [←Iic_union_Ioc_eq_Iic huv,measure_union (Iic_disjoint_Ioc (le_refl u)) measurableSet_Ioc]
  unfold cdf; rw [he,ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]; ring

theorem cdf_cont {μ:Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ] : Continuous (cdf μ) := by
  apply continuous_iff_continuousAt.2
  intro t
  have hf : IntegrableOn (fun _:ℝ=>(1:ℝ)) (Iic (t+1)) μ := (integrable_const _).integrableOn
  have H := hf.continuousOn_Iic_primitive_Iic
  have He : (fun b=>∫ x in Iic b,(1:ℝ) ∂μ)=cdf μ := by
    funext b
    simp [cdf,Measure.real,Measure.restrict_apply,MeasurableSet.univ]
  rw [He] at H
  exact (H t (show t∈Iic (t+1) by simp)).continuousAt (Iic_mem_nhds (by linarith))

theorem θ_cont {μ:Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ] (c:ℂ) : Continuous (θ μ c) := by
  unfold θ; exact ((((continuous_const.add (continuous_id.div_const 2)).add continuous_const).sub continuous_const).add (continuous_const.mul cdf_cont))

theorem θ_inc {μ:Measure ℝ} [IsFiniteMeasure μ] (c:ℂ) {u v:ℝ} (huv:u≤v) :
  θ μ c v-θ μ c u=(v-u)/2+Real.pi*(μ (Ioc u v)).toReal := by
  have H := cdf_diff (μ:=μ) huv
  unfold θ; linarith [congrArg (fun x:ℝ=>Real.pi*x) H]

theorem θ_strict {μ:Measure ℝ} [IsFiniteMeasure μ] (c:ℂ) : StrictMono (θ μ c) := by
  intro u v huv
  have H := θ_inc (μ:=μ) c huv.le
  linarith [mul_nonneg Real.pi_pos.le (ENNReal.toReal_nonneg (a:=μ (Ioc u v)))]

theorem arg_point {t s:ℝ} (ht:t∈angles) (hs:s∈Ioo 0 (2*Real.pi)) (hne:s≠t) :
    Tendsto (fun n=>Complex.arg (kernel (w n t) s)) atTop (𝓝 (argLimit t s)) := by
  have hK : Tendsto (fun n=>kernel (w n t) s) atTop (𝓝 (DiskEscape.chord (t-s))) := by
    have H := (Complex.continuous_ofReal.continuousAt.tendsto.comp r_lim).mul_const (cis (t-s))
    have I : Tendsto (fun n=>1-(r n:ℂ)*cis (t-s)) atTop (𝓝 (1-cis (t-s))) := by
      simpa [Function.comp_def] using (tendsto_const_nhds (x:=(1:ℂ))).sub H
    apply I.congr'
    exact Eventually.of_forall (fun n=>(kernel_rad n t s).symm)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hh := DiskEscape.chord_pos (d:=t-s) (by linarith) (by linarith [ht.2,hs.1])
    have H := (DiskEscape.arg_cont hh.2).tendsto.comp hK
    rw [hh.1] at H
    have he : argLimit t s=(t-s)/2-Real.pi/2 := by rw [argLimit,Set.indicator_of_mem (show s∈Iic t from hlt.le)]; ring
    rw [he]; exact H
  · have hh := DiskEscape.chord_neg (d:=t-s) (by linarith [ht.1,hs.2]) (by linarith)
    have H := (DiskEscape.arg_cont hh.2).tendsto.comp hK
    rw [hh.1] at H
    have he : argLimit t s=(t-s)/2+Real.pi/2 := by rw [argLimit,Set.indicator_of_notMem (show s∉Iic t from not_le_of_gt hgt),sub_zero]
    rw [he]; exact H

theorem ae_interior {μ:Measure ℝ} [NullSingletonClass μ] (hs:μ anglesᶜ=0) : ∀ᵐ s∂μ, s∈Ioo 0 (2*Real.pi) := by
  have hAE : ∀ᵐ s∂μ, s∈angles := ae_iff.2 hs
  have h0 : ∀ᵐ s∂μ,s≠0 := μ.ae_ne _
  have h1 : ∀ᵐ s∂μ,s≠2*Real.pi := μ.ae_ne _
  filter_upwards [hAE,h0,h1] with s h ha hb
  exact ⟨lt_of_le_of_ne h.1 (Ne.symm ha),lt_of_le_of_ne h.2 hb⟩

theorem arg_integral_limit {μ:Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] (hs:μ anglesᶜ=0) {t:ℝ} (ht:t∈angles) :
  Tendsto (fun n=>∫ s,Complex.arg (kernel (w n t) s) ∂μ) atTop (𝓝 (∫ s,argLimit t s ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => Real.pi)
  · intro n
    have hc : Continuous (fun s=>Complex.arg (kernel (w n t) s)) := by
      apply continuous_iff_continuousAt.2
      intro s
      have H : Continuous (kernel (w n t)) := by unfold kernel; exact continuous_const.sub (continuous_const.mul (cis_cont.comp continuous_neg))
      exact (DiskEscape.arg_cont (kernel_pos_re (w_disk n t) s)).comp H.continuousAt
    exact hc.aestronglyMeasurable
  · exact integrable_const _
  · intro n; exact ae_of_all _ (fun s=>by rw [Real.norm_eq_abs]; exact Complex.abs_arg_le_pi _)
  · filter_upwards [ae_interior hs,μ.ae_ne t] with s ha hn
    exact arg_point ht ha hn

theorem argLimit_integral {μ:Measure ℝ} [IsProbabilityMeasure μ] (hs:μ anglesᶜ=0) (t:ℝ) :
    ∫ s, argLimit t s ∂μ=t/2-(∫ s:ℝ,s ∂μ)/2+Real.pi/2-Real.pi*cdf μ t := by
  have hres : μ.restrict angles=μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hs)
  have hi : Integrable (fun s:ℝ=>s) μ := by
    have H := (continuous_id.continuousOn : ContinuousOn (fun s:ℝ=>s) angles).integrableOn_compact (μ:=μ) angles_compact
    change IntegrableOn (fun s:ℝ=>s) angles μ at H
    unfold IntegrableOn at H; rwa [hres] at H
  have hi2 : Integrable (fun s:ℝ=>s/2) μ := hi.div_const 2
  have hci : Integrable ((Iic t).indicator (fun _ : ℝ=>Real.pi)) μ := (integrable_const _).indicator measurableSet_Iic
  simp only [argLimit,sub_div]
  have hA : Integrable (fun s:ℝ=>t/2-s/2) μ := (integrable_const _).sub hi2
  have hB : Integrable (fun s:ℝ=>t/2-s/2+Real.pi/2) μ := hA.add (integrable_const _)
  have H1 : (∫ s, t/2-s/2+Real.pi/2-(Iic t).indicator (fun _=>Real.pi) s ∂μ)=(∫ s, t/2-s/2+Real.pi/2 ∂μ)-(∫ s,(Iic t).indicator (fun _=>Real.pi) s ∂μ) := integral_sub hB hci
  have H2 : (∫ s, t/2-s/2+Real.pi/2 ∂μ)=(∫ s,t/2-s/2 ∂μ)+(∫ _s:ℝ,Real.pi/2 ∂μ) := integral_add hA (integrable_const _)
  have H3 : (∫ s,t/2-s/2 ∂μ)=(∫ _s:ℝ,t/2 ∂μ)-(∫ s,s/2 ∂μ) := integral_sub (integrable_const _) hi2
  rw [H1,H2,H3,integral_const,integral_const,integral_div,integral_indicator_const _ measurableSet_Iic]
  simp [cdf,Measure.real,smul_eq_mul]; ring

theorem θn_lim {μ:Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] (hs:μ anglesᶜ=0) (c:ℂ) {t:ℝ} (ht:t∈angles) :
  Tendsto (fun n=>θn μ c n t) atTop (𝓝 (θ μ c t)) := by
  have H := (tendsto_const_nhds (x:=Complex.arg c+t)).sub (arg_integral_limit hs ht)
  rw [argLimit_integral hs t] at H
  have he : Complex.arg c+t-(t/2-(∫ s:ℝ,s ∂μ)/2+Real.pi/2-Real.pi*cdf μ t)=θ μ c t := by unfold θ; ring
  rw [he] at H; exact H

end
end WAT
