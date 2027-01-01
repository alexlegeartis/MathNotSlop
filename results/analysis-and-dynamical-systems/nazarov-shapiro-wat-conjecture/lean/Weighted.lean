import Core
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open MeasureTheory Filter
open scoped ENNReal Topology
namespace WAT

lemma positive_weight_decay
    (rl : ∀ ν : Measure ℝ, IsFiniteMeasure ν → ν ≪ volume →
      Tendsto (moment ν) atTop (𝓝 0))
    {μ : Measure ℝ} [IsFiniteMeasure μ] {a g : ℝ → ℝ}
    (ha : Measurable a) (hac : μ.map a ≪ volume)
    (hg : Measurable g) (hg0 : ∀ t, 0 ≤ g t) (hg1 : ∀ t, g t ≤ 1) :
    Tendsto (fun n : ℕ => ∫ t, (g t : ℂ) * cis (-(a t))^n ∂μ) atTop (𝓝 0) := by
  let f : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (g t)
  have hf : Measurable f := hg.ennreal_ofReal
  have hb : f ≤ᵐ[μ] 1 := Eventually.of_forall fun t => by
    simpa [f] using ENNReal.ofReal_le_ofReal (hg1 t)
  have hl : μ.withDensity f ≤ μ := by
    exact (withDensity_mono hb).trans (le_of_eq (withDensity_one (μ := μ)))
  haveI : IsFiniteMeasure (μ.withDensity f) :=
    ⟨lt_of_le_of_lt (hl Set.univ) (measure_lt_top _ _)⟩
  have hν : (μ.withDensity f).map a ≪ volume := by
    apply Measure.AbsolutelyContinuous.trans _ hac
    have H : (μ.withDensity f).map a ≤ μ.map a := by
      refine Measure.le_iff.mpr ?_
      intro s hs
      rw [Measure.map_apply ha hs,Measure.map_apply ha hs]
      exact hl _
    exact Measure.absolutelyContinuous_of_le H
  refine (rl _ inferInstance hν).congr' (Eventually.of_forall fun n => ?_)
  unfold moment
  have hcont : Continuous (fun t : ℝ => cis (-t)^n) :=
    (cis_cont.comp continuous_neg).pow n
  rw [integral_map ha.aemeasurable hcont.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hf
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [f, ENNReal.toReal_ofReal (hg0 t), Complex.real_smul]
end WAT
