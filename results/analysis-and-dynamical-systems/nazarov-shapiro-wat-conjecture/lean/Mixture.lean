import Core
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace WAT
noncomputable section
-- Apply with σ = m.restrict Eᶜ, ν = m and b the original boundary ratio.
def poissonWeight (z : ℂ) (t : ℝ) : ℝ :=
  if ‖z‖ < 1 then (1-‖z‖^2)/‖1-z*cis t‖^2 else 0

lemma mixture {σ ν : Measure ℝ} [IsFiniteMeasure σ] [IsFiniteMeasure ν]
    {b : ℝ → ℂ} (hb : Measurable b) (hi : ∀ᵐ s ∂σ, ‖b s‖ < 1)
    (poisson : ∀ z : ℂ, ‖z‖ < 1 →
      Integrable (poissonWeight z) ν ∧ (∫ t, poissonWeight z t ∂ν) = 1 ∧
      ∀ n : ℕ, (∫ t, poissonWeight z t • (cis (-t)^n) ∂ν) = z^n) :
    ∃ ξ : Measure ℝ, IsFiniteMeasure ξ ∧ ξ ≪ ν ∧
      ∀ n : ℕ, moment ξ n = ∫ s, b s ^ n ∂σ := by
  let P (p : ℝ × ℝ) := poissonWeight (b p.1) p.2
  have pm : Measurable P := by
    have H : Measurable (fun p : ℝ × ℝ => b p.1) := hb.comp measurable_fst
    have G : Measurable (fun p : ℝ × ℝ => cis p.2) := cis_cont.measurable.comp measurable_snd
    unfold P poissonWeight
    exact Measurable.ite (measurableSet_lt H.norm measurable_const)
      ((measurable_const.sub (H.norm.pow_const 2)).div
       ((measurable_const.sub (H.mul G)).norm.pow_const 2)) measurable_const
  have pn (p : ℝ × ℝ) : 0 ≤ P p := by
    unfold P poissonWeight
    split
    · next hz => exact div_nonneg (by nlinarith [norm_nonneg (b p.1)]) (sq_nonneg _)
    · exact le_rfl
  have pi' : Integrable P (σ.prod ν) := by
    apply (integrable_prod_iff pm.aestronglyMeasurable).mpr
    refine ⟨hi.mono fun s hs => (poisson _ hs).1, (integrable_const (1:ℝ)).congr ?_⟩
    filter_upwards [hi] with s hs
    simp only [Real.norm_eq_abs,abs_of_nonneg (pn _)]
    exact (poisson _ hs).2.1.symm
  let f (p : ℝ × ℝ) := ENNReal.ofReal (P p)
  let ρ := (σ.prod ν).withDensity f
  haveI : IsFiniteMeasure ρ := by
    constructor
    unfold ρ
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact pi'.lintegral_lt_top
  refine ⟨ρ.map Prod.snd, inferInstance, ?_, ?_⟩
  · intro s hs
    apply measure_mono_null (subset_toMeasurable ν s)
    rw [Measure.map_apply measurable_snd (measurableSet_toMeasurable ν s)]
    apply withDensity_absolutelyContinuous
    have hh := (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := ν)).absolutelyContinuous
    rw [← Measure.map_apply measurable_snd (measurableSet_toMeasurable ν s)]
    exact hh (by rw [measure_toMeasurable, hs])
  · intro n
    have hcont : Continuous (fun t : ℝ => cis (-t)^n) := (cis_cont.comp continuous_neg).pow n
    have H : Integrable (fun p : ℝ × ℝ => P p • (cis (-p.2)^n)) (σ.prod ν) := by
      refine pi'.mono' (pm.aestronglyMeasurable.smul
        (hcont.measurable.comp measurable_snd).aestronglyMeasurable) ?_
      filter_upwards with p
      simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pn p),norm_pow,cis_norm,one_pow,mul_one,le_refl]
    unfold moment
    rw [integral_map measurable_snd.aemeasurable hcont.aestronglyMeasurable]
    unfold ρ f
    rw [integral_withDensity_eq_integral_toReal_smul pm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (pn _)]
    rw [integral_prod _ H]
    exact integral_congr_ae (hi.mono fun s hs => (poisson _ hs).2.2 n)
end
end WAT
