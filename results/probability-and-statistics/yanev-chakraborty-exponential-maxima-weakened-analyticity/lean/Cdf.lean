import Sample
open MeasureTheory Set Filter
open scoped ENNReal Interval
noncomputable section
namespace Maxima

theorem real_prod_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure ν] {E : Set (α×β)}
    (hE : MeasurableSet E) :
    (μ.prod ν).real E = ∫ x, ν.real ((Prod.mk x)⁻¹' E) ∂μ := by
  rw [measureReal_def,Measure.prod_apply hE]
  exact (integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
    (Eventually.of_forall (fun _=>measure_lt_top _ _))).symm

theorem last_equiv (n : ℕ) (x : Fin (n+1)→ℝ) :
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) (Fin.last n) x =
      (x (Fin.last n), Fin.init x) := by
  change (x (Fin.last n),Fin.removeNth (Fin.last n) x)=(x (Fin.last n),Fin.init x)
  simp [Fin.removeNth,Fin.init]

theorem cdf_step {f : ℝ → ℝ} (hf : Pdf f) (m r : ℕ) (z : ℝ) :
    statCDF f (translated m (r+1)) z =
      ∫ x, statCDF f (translated m r) (z-x/((m+r+1:ℕ):ℝ)) ∂law f := by
  letI : IsProbabilityMeasure (law f) := law_prob hf
  letI : IsProbabilityMeasure (sampleLaw f (m+r)) := sample_prob hf (m+r)
  let d := m+r+1
  let E : Set (ℝ × (Fin (m+r)→ℝ)) := {p | translated m r p.2+p.1/(d:ℝ) ≤ z}
  have hE : MeasurableSet E := measurableSet_le
    (((translated_cont m r).measurable.comp measurable_snd).add (measurable_fst.div_const _)) measurable_const
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin d=>ℝ) (Fin.last (m+r))
  have hpres : MeasurePreserving e (sampleLaw f d) ((law f).prod (sampleLaw f (m+r))) :=
    measurePreserving_piFinSuccAbove (fun _=>law f) (Fin.last (m+r))
  have he : e ⁻¹' E = translated m (r+1) ⁻¹' Iic z := by
    ext x
    change e x ∈ E ↔ translated m (r+1) x ∈ Iic z
    rw [show e x = (x (Fin.last (m+r)),Fin.init x) from last_equiv (m+r) x]
    rfl
  have H : sampleLaw f d (translated m (r+1) ⁻¹' Iic z) =
      (law f).prod (sampleLaw f (m+r)) E := by
    rw [← he,← Measure.map_apply e.measurable hE,hpres.map_eq]
  unfold statCDF
  rw [measureReal_def]
  change (sampleLaw f d (translated m (r+1) ⁻¹' Iic z)).toReal = _
  rw [H,← measureReal_def,real_prod_apply _ _ hE]
  apply integral_congr_ae
  filter_upwards with x
  have hsec : (Prod.mk x)⁻¹' E = translated m r ⁻¹' Iic (z-x/(d:ℝ)) := by
    ext y; change translated m r y + x/(d:ℝ) ≤ z ↔ translated m r y ≤ z-x/(d:ℝ)
    exact le_sub_iff_add_le.symm
  rw [hsec]

theorem cdf_raw {f : ℝ → ℝ} (hf : Pdf f) (m r : ℕ) {z : ℝ}
    (hz : 0 ≤ z) : statCDF f (translated m r) z = raw m f r z := by
  induction r generalizing z with
  | zero => exact max_cdf hf m hz
  | succ r ih =>
    let d := m+r+1
    have hd : 0 < (d:ℝ) := by positivity
    rw [cdf_step hf,law_integral hf]
    change (∫ x in Ici (0:ℝ), f x*statCDF f (translated m r) (z-x/(d:ℝ))) =
      ∫ v in (0:ℝ)..z, (d:ℝ)*f ((d:ℝ)*v)*raw m f r (z-v)
    have hcomp (x : ℝ) (hx : x∈Ici (0:ℝ)) :
        f x*statCDF f (translated m r) (z-x/(d:ℝ)) =
          (Icc (0:ℝ) ((d:ℝ)*z)).indicator (fun x=>f x*raw m f r (z-x/(d:ℝ))) x := by
      by_cases h : x≤(d:ℝ)*z
      · have hy : 0 ≤ z-x/(d:ℝ) := sub_nonneg.mpr ((div_le_iff₀ hd).mpr (by simpa only [mul_comm] using h))
        rw [ih hy,indicator_of_mem (show x∈Icc (0:ℝ) ((d:ℝ)*z) from ⟨hx,h⟩)]
      · have hy : z-x/(d:ℝ)<0 := sub_neg.mpr ((lt_div_iff₀ hd).mpr (by
            simpa only [mul_comm] using (lt_of_not_ge h)))
        rw [cdf_nonpositive hf m r hy,mul_zero,indicator_of_notMem]
        exact fun hh=>h hh.2
    rw [setIntegral_congr_fun measurableSet_Ici hcomp,integral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc]
    have hinter : Icc (0:ℝ) ((d:ℝ)*z) ∩ Ici 0 = Icc 0 ((d:ℝ)*z) :=
      inter_eq_left.mpr Icc_subset_Ici_self
    rw [hinter,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (mul_nonneg hd.le hz)]
    have he := intervalIntegral.smul_integral_comp_mul_left
      (fun x => f x * raw m f r (z-x/(d:ℝ))) (a:=0) (b:=z) (d:ℝ)
    rw [smul_eq_mul,mul_zero] at he
    rw [← he,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp only
    rw [mul_div_cancel_left₀ v hd.ne']
    ring

theorem distribution_raw {f : ℝ → ℝ} (hf : Pdf f) {m r : ℕ}
    (h : DistributionIdentity f m r) : RawId m r f := by
  intro z hz
  rw [← cdf_raw hf m r hz, cdf_congr h z, max_cdf hf (m+r) hz]

end Maxima
