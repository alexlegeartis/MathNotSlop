/-
Duerinckx--Ley--Swan, Maximum likelihood characterization of distributions,
arXiv:1207.2805v2 (29 Dec 2012), §8 p.27.
https://arxiv.org/pdf/1207.2805v2#page=27
Formalization of MathNotSlop note duerinckx-ley-swan-mixture-mle,
source b8686af6b61832360890a8defcd80aa909639fab.

All main results for the stated regular location and scale families are
formalized; no arbitrary parameter-group or minimum-sample-size result is
asserted. The only externally supplied known theorem for the log-family
characterization is CompactEmpiricalApprox (a compact-space specialization
of the classical Varadarajan weak empirical-measure approximation theorem).
Its typed hypothesis is explicit in the theorem signatures. No custom
axioms are introduced. The Student five-sample proof, all mixture
regularity and Gaussian threshold/refutation results do not use that input.
-/
import AE
import Singular
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal Interval

namespace DLS
noncomputable section
set_option maxHeartbeats 1500000

/-- Exact regular arbitrary-mixture implication for the source's location problem. -/
theorem regular_location_mixture_characterization {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ω→ℝ→ℝ) (E : Ω→ℝ)
    (hm : Measurable (Function.uncurry F)) (he : Integrable E μ)
    (hb : ∀ a x, |F a x|≤E a) (hd : ∀ a, Density (F a))
    (hc : ∀ a, Continuous (F a)) (hv : ∀ a, Vanishes (F a))
    (g : ℝ→ℝ) (hg : Density g) (hcg : Continuous g) (hE : CompactEmpiricalApprox 1)
    (hcommon : CommonLocation (mixture μ F) g) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∀ x, g x=C*(mixture μ F x)^c := by
  obtain ⟨hD,hC,hV⟩ := regular_mixture μ F E hm he hb hd hc hv
  exact location_characterization _ _ hD hg hC hcg hV hE hcommon

/-- The canonical Gaussian mixture with finite inverse-square-root moment is
    identifiable in the location family up to normalized positive powers. -/
theorem gaussian_location_mixture_characterization {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω→ℝ) (hv : Measurable v) (hp : ∀ a, 0<v a)
    (hfin : invMoment μ v<∞) (g : ℝ→ℝ) (hg : Density g) (hcg : Continuous g)
    (hE : CompactEmpiricalApprox 1) (hm : CommonLocation (gaussianMixReal μ v) g) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∀ x, g x=C*(gaussianMixReal μ v x)^c := by
  obtain ⟨hD,hC,hV,_⟩ := gaussian_mix_finite_moment μ v hv hp hfin
  exact location_characterization _ _ hD hg hC hcg hV hE hm

/-- The Gaussian scale mixture conclusion needs no inverse-scale moment.
    The canonical extended density and this real-valued density agree at all
    nonzero observations by gaussian_mix_away. -/
theorem gaussian_scale_mixture_characterization {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω→ℝ) (hv : Measurable v) (hp : ∀ a, 0<v a)
    {k : ℕ} (i0 : Fin k) (σ : Fin k→ℝ) (hσ : ∀ i, |σ i|=1)
    (g : ℝ→ℝ) (hg : Integrable g) (hpg : ∀ i z, 0<g (σ i*Real.exp z))
    (hcg : ∀ i, Continuous (SignDensity σ g i)) (hE : CompactEmpiricalApprox k)
    (hm : CommonScale σ (gaussianMixReal μ v) g) :
    ∃ c : ℝ, 0<c ∧ ∃ C : Fin k→ℝ, (∀ i, 0<C i) ∧ ∀ i z,
      g (σ i*Real.exp z)=C i*|σ i*Real.exp z|^(c-1)*(gaussianMixReal μ v (σ i*Real.exp z))^c := by
  have H := gaussian_mix_log_regular μ v hv hp σ hσ
  have hpf (i : Fin k) (z : ℝ) : 0<gaussianMixReal μ v (σ i*Real.exp z) := by
    have e := (H i).1 z
    unfold SignDensity at e
    exact (mul_pos_iff.mp e).resolve_right (fun k=>by linarith [k.1,Real.exp_pos z]) |>.2
  exact scale_characterization i0 σ _ g hσ hg hpf hpg (fun i=>(H i).2.1) hcg (fun i=>(H i).2.2) hE hm

end
end DLS

#print axioms DLS.location_characterization
#print axioms DLS.location_characterization_ae
#print axioms DLS.location_power_converse
#print axioms DLS.scale_characterization
#print axioms DLS.scale_power_converse
#print axioms DLS.student_balanced_unique
#print axioms DLS.student_density_characterization
#print axioms DLS.symmetric_anchor
#print axioms DLS.empirical_to_population
#print axioms DLS.continuous_family_affine
#print axioms DLS.regular_mixture
#print axioms DLS.location_scale_mixture
#print axioms DLS.location_translation_mixture
#print axioms DLS.scale_mixture_log_regular
#print axioms DLS.gaussian_mix_away
#print axioms DLS.gaussian_mix_zero_threshold
#print axioms DLS.gaussian_mix_finite_moment
#print axioms DLS.gaussian_mix_log_regular
#print axioms DLS.gaussian_mix_total_mass
#print axioms DLS.gaussian_singular_location_maximizers
#print axioms DLS.nonidentifiable_singular_gaussian_pair
#print axioms DLS.regular_location_mixture_characterization
#print axioms DLS.gaussian_location_mixture_characterization
#print axioms DLS.gaussian_scale_mixture_characterization
#check DLS.location_characterization
#check DLS.location_characterization_ae
#check DLS.scale_characterization
#check DLS.student_density_characterization
#check DLS.gaussian_mix_zero_threshold
#check DLS.gaussian_singular_location_maximizers
#check DLS.nonidentifiable_singular_gaussian_pair
