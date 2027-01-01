import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Envelope
import IdentifyRates
import Sorted
import Gibbs
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace BKV
noncomputable section
variable {k : ℕ} (μ : Measure (Sample k)) [IsProbabilityMeasure μ]
/-- The probability law of the sum; the density is the concrete convolution
    defined in Kernel.lean, with zero outside the positive half-line. -/
def obsLaw (p : Param k) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (density μ p x))
/-- Basic previously established exponential-sum distribution facts: convolution
    with the slow exponential gives the density above, normalization,
    first moment by linearity, and the product Laplace transform. -/
structure ModelFacts : Prop where
  prob : ∀ p : Param k, Good p → IsProbabilityMeasure (obsLaw μ p)
  pdf : ∀ p : Param k, Good p → Integrable (density μ p) volume ∧ (∫ x,density μ p x)=1
  first : ∀ p : Param k, Good p → Integrable id (obsLaw μ p) ∧
    (∫ x,x ∂obsLaw μ p)=p.1⁻¹+∑ i,p.2 i
  laplace : ∀ p : Param k, Good p → ∀ s : ℝ, 0<s →
    (∫ x,Real.exp (-s*x) ∂obsLaw μ p)=(∏ i,(1+reciprocals p i*s))⁻¹
lemma density_nonneg (hμ : UnitExpLaw μ) {p : Param k} (hp : Good p) (x : ℝ) :
    0≤density μ p x := by
  by_cases hx : 0<x
  · exact (density_pos μ hμ hp hx).le
  · simp [density,hx]
lemma density_zero {p : Param k} {x : ℝ} (hx : x≤0) : density μ p x=0 := by simp [density,not_lt.mpr hx]
lemma obs_positive (p : Param k) : ∀ᵐ x ∂obsLaw μ p, 0<x := by
  rw [ae_iff]
  unfold obsLaw
  have H : MeasurableSet {x : ℝ | ¬0<x} := measurableSet_lt measurable_const measurable_id |>.compl
  rw [withDensity_apply _ H]
  calc
    _ = ∫⁻ x in {x : ℝ | ¬0<x},(0:ENNReal) := by
      apply setLIntegral_congr_fun H
      intro x hx
      simp [density,show ¬0<x from hx]
    _ = 0 := by simp
lemma obs_integral (hμ : UnitExpLaw μ) {p : Param k} (hp : Good p) (g : ℝ→ℝ) :
    (∫ x,g x ∂obsLaw μ p) = ∫ x,density μ p x*g x := by
  unfold obsLaw
  rw [integral_withDensity_eq_integral_toReal_smul (density_measurable μ hμ hp).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g]
  simp_rw [ENNReal.toReal_ofReal (density_nonneg μ hμ hp _),smul_eq_mul]
lemma obs_integrable_iff (hμ : UnitExpLaw μ) {p : Param k} (hp : Good p) {g : ℝ→ℝ} :
    Integrable g (obsLaw μ p) ↔ Integrable (fun x => density μ p x*g x) volume := by
  unfold obsLaw
  rw [integrable_withDensity_iff_integrable_smul' (density_measurable μ hμ hp).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (density_nonneg μ hμ hp _),smul_eq_mul]
lemma obs_logmin (hμ : UnitExpLaw μ) {p : Param k} (hp : Good p) :
    Integrable (fun x => Real.log (min x 1)) (obsLaw μ p) := by
  rw [obs_integrable_iff μ hμ hp]
  let C := p.1*(1+p.1)^k
  have hC : 0<C := mul_pos hp.1 (pow_pos (add_pos zero_lt_one hp.1) _)
  have HI : IntegrableOn Real.log (Ioc (0:ℝ) 1) volume := intervalIntegral.intervalIntegrable_log'.1
  have Hbound : Integrable ((Ioc (0:ℝ) 1).indicator (fun x => C*|Real.log x|)) volume :=
    (integrable_indicator_iff measurableSet_Ioc).2 (HI.abs.const_mul C)
  apply Hbound.mono'
  · exact ((density_measurable μ hμ hp).mul (Real.measurable_log.comp (by fun_prop))).aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    by_cases hx : 0<x
    · by_cases hx1 : x≤1
      · rw [min_eq_left hx1,Set.indicator_of_mem (show x∈Ioc (0:ℝ) 1 from ⟨hx,hx1⟩),
          Real.norm_eq_abs,abs_mul,abs_of_nonneg (density_nonneg μ hμ hp x)]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        apply (density_upper μ hμ hp hx).trans
        unfold C
        have h1 : p.1*Real.exp (-p.1*x)≤p.1 := by
          exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hp.1 hx])) hp.1.le).trans_eq (mul_one _)
        have h2 : (1+p.1*x)^k≤(1+p.1)^k := by
          apply pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg hp.1.le hx.le))
          nlinarith only [mul_le_mul_of_nonneg_left hx1 hp.1.le]
        exact mul_le_mul h1 h2 (pow_nonneg (add_nonneg zero_le_one (mul_nonneg hp.1.le hx.le)) _) hp.1.le
      · simp [min_eq_right (not_le.mp hx1).le,Set.indicator, hx1]
    · have hnot : x∉Ioc (0:ℝ) 1 := fun h => hx h.1
      simp [density,hx,hnot]
lemma mean_positive (hM : ModelFacts μ) {p : Param k} (hp : Good p) :
    0<∫ x,x ∂obsLaw μ p := by
  rw [(hM.first p hp).2]
  exact add_pos_of_pos_of_nonneg (inv_pos.mpr hp.1) (Finset.sum_nonneg fun i _ => (hp.2.2 i).1)
lemma obs_id (hM : ModelFacts μ) {p q : Param k} (hp : Good p) (hq : Good q)
    (he : obsLaw μ p=obsLaw μ q) : p=q := by
  have H (s : ℝ) (hs : 0<s) : ∏ i,(1+reciprocals p i*s)=∏ i,(1+reciprocals q i*s) := by
    have H1 := hM.laplace p hp s hs
    have H2 := hM.laplace q hq s hs
    rw [he,H2] at H1
    exact inv_injective H1.symm
  exact param_recovery (sorted_recovery (reciprocals_anti hp) (reciprocals_anti hq) (identify_rates _ _ H))
lemma log_integrable (hμ : UnitExpLaw μ) (hM : ModelFacts μ) {p₀ p : Param k} (h₀ : Good p₀) (hp : Good p) :
    Integrable (logDensity μ p) (obsLaw μ p₀) := by
  letI : IsProbabilityMeasure (obsLaw μ p₀) := hM.prob _ h₀
  refine (envelope_integrable (obsLaw μ p₀) k p.1 p.1 (hM.first p₀ h₀).1 (obs_logmin μ hμ h₀)).mono'
    (logDensity_measurable μ hμ hp).aestronglyMeasurable ?_
  filter_upwards [obs_positive μ p₀] with x hx
  simpa only [Real.norm_eq_abs] using log_envelope μ hμ hp.1 (show p∈box k p.1 p.1 from ⟨⟨le_rfl,le_rfl⟩,hp.2⟩) hx
def expectedLog (p₀ p : Param k) : ℝ := ∫ x,logDensity μ p x ∂obsLaw μ p₀
lemma expectedLog_max (hμ : UnitExpLaw μ) (hM : ModelFacts μ) {p₀ p : Param k}
    (h₀ : Good p₀) (hp : Good p) : expectedLog μ p₀ p≤expectedLog μ p₀ p₀ ∧
      (expectedLog μ p₀ p=expectedLog μ p₀ p₀ → p=p₀) := by
  have hs : ∀ᵐ x ∂(volume : Measure ℝ), (0<density μ p₀ x ∧ 0<density μ p x) ∨
      (density μ p₀ x=0 ∧ density μ p x=0) := Eventually.of_forall fun x => by
    rcases le_or_gt x 0 with hx|hx
    · exact Or.inr ⟨density_zero μ hx,density_zero μ hx⟩
    · exact Or.inl ⟨density_pos μ hμ h₀ hx,density_pos μ hμ hp hx⟩
  have H := gibbs hs (hM.pdf p₀ h₀).1 (hM.pdf p hp).1 ((hM.pdf p₀ h₀).2.trans (hM.pdf p hp).2.symm)
    ((obs_integrable_iff μ hμ h₀).1 (log_integrable μ hμ hM h₀ h₀))
    ((obs_integrable_iff μ hμ h₀).1 (log_integrable μ hμ hM h₀ hp))
  unfold expectedLog
  rw [obs_integral μ hμ h₀,obs_integral μ hμ h₀]
  exact ⟨H.1,fun e => (obs_id μ hM h₀ hp (H.2 e)).symm⟩
lemma expectedLog_cont (hμ : UnitExpLaw μ) (hM : ModelFacts μ) {p₀ : Param k}
    (h₀ : Good p₀) {l u : ℝ} (hl : 0<l) :
    ContinuousOn (expectedLog μ p₀) (box k l u) := by
  intro p hp
  letI : IsProbabilityMeasure (obsLaw μ p₀) := hM.prob _ h₀
  apply tendsto_integral_filter_of_dominated_convergence (envelope k l u)
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact (logDensity_measurable μ hμ (box_good hl hq)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with q hq
    filter_upwards [obs_positive μ p₀] with x hx
    simpa only [Real.norm_eq_abs] using log_envelope μ hμ hl hq hx
  · exact envelope_integrable _ _ _ _ (hM.first _ h₀).1 (obs_logmin μ hμ h₀)
  · filter_upwards [obs_positive μ p₀] with x hx
    exact ((logDensity_continuous μ hμ hx).mono (fun q hq => box_good hl hq)) p hp
end
end BKV
