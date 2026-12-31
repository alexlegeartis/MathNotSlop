import Original
import Mathlib.MeasureTheory.Measure.WithDensity
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Topology Interval
namespace KDC

-- In this Mathlib revision, ∞ is C^∞, while ⊤ denotes real analyticity.
-- The earlier explicit square-root approximants actually satisfy the stronger
-- analytic property. The following literal C^∞ statements do not impose it.
def CInfAdmissible (P : Data) (f : ℝ→ℝ) : Prop :=
  Admissible P f ∧ ContDiffOn ℝ (↑(⊤ : ℕ∞)) f (I P)
def cinfDRange (P : Data) : Set ℝ :=
  {d | ∃ f : ℝ→ℝ,CInfAdmissible P f ∧ D P f=d}
def cinfSRange (P : Data) : Set ℝ :=
  {r | ∃ f : ℝ→ℝ,CInfAdmissible P f ∧ U P f-D P f=r}

theorem analytic_imp_cinf (P : Data) {f : ℝ→ℝ} (hf : SmoothAdmissible P f) :
    CInfAdmissible P f := ⟨hf.1,hf.2.of_le le_top⟩

theorem cinf_D_closure (P : Data) : closure (cinfDRange P)=H P '' I P := by
  apply le_antisymm
  · exact closure_minimal (fun d ⟨f,hf,he⟩=>he ▸ D_in_H_range P f hf.1) (H_range_closed P)
  · rw [←dRange_closure P true]
    apply closure_mono
    rintro d ⟨f,hf,hsm,he⟩
    exact ⟨f,analytic_imp_cinf P (hsm rfl),he⟩

theorem cinf_upper_infimum (P : Data) :
    sInf (cinfSRange P)=P.s/ell P*sInf (numeratorG P '' Z P) := by
  have hsub : sRange P true ⊆ cinfSRange P := by
    rintro r ⟨f,hf,hsm,he⟩
    exact ⟨f,analytic_imp_cinf P (hsm rfl),he⟩
  have hsuper : cinfSRange P⊆sRange P false := by
    rintro r ⟨f,hf,he⟩
    exact ⟨f,hf.1,by simp,he⟩
  have hne := (sRange_nonempty P true).mono hsub
  have hb := (surplus_range_bddBelow P false).mono hsuper
  have hlo := csInf_le_csInf (surplus_range_bddBelow P false) hne hsuper
  have hhi := csInf_le_csInf hb (sRange_nonempty P true) hsub
  rw [upper_surplus_infimum_literal] at hlo hhi
  exact le_antisymm hhi hlo

theorem cinf_fixed_lower_sharp (P : Data) :
    lower P∈closure (cinfDRange P) ↔ PointMass P := by
  rw [cinf_D_closure,← dRange_closure P false,fixed_lower_sharp_iff]

theorem cinf_fixed_upper_sharp (P : Data) :
    sInf (cinfSRange P)=0 ↔ alpha P=0 ∨ beta P=0 := by
  rw [cinf_upper_infimum,← upper_surplus_infimum_literal P false,fixed_upper_sharp_iff]

theorem cinf_endpoint_optimal (P : Data) (u v : ℝ) (hu : 0≤u) (hv : 0≤v) :
    ∃ Q : Data,Q.a=P.a ∧ Q.b=P.b ∧ Q.s=P.s ∧ alpha Q=u ∧ beta Q=v ∧
      sInf (cinfSRange Q)=endpointCorrection Q := by
  obtain ⟨Q,h1,h2,h3,h4,h5,h6⟩ := endpoint_correction_optimal P u v hu hv false
  refine ⟨Q,h1,h2,h3,h4,h5,?_⟩
  rw [cinf_upper_infimum,←upper_surplus_infimum_literal Q false,h6]

theorem cinf_variance_optimal (c : ℝ) (hc : 1<c) :
    ∃ P : Data,∃ f : ℝ→ℝ,CInfAdmissible P f ∧
      D P f-lower P < c*(P.s/ell P*varianceMass P) := by
  obtain ⟨P,f,hf,hh⟩ := variance_coefficient_optimal c hc
  exact ⟨P,f,analytic_imp_cinf P hf,hh⟩

-- Converse hinge construction, independent of the special analytic family.
theorem curvature_converse (P : Data) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ : ∀ᵐ z∂μ,z∈I P) (c : ℝ) :
    Admissible P (fun t=>c+P.s*absAvg μ t) := by
  let f : ℝ→ℝ := fun t=>c+P.s*absAvg μ t
  have hd (t : ℝ) : HasDerivAt f (P.s*(2*μ.real (Iio t)-1)) t :=
    ((absAvg_hasDeriv P hμ t).const_mul P.s).const_add c
  have hdiff : Differentiable ℝ f := fun t=>(hd t).differentiableAt
  have hmono : Monotone (deriv f) := by
    intro x y hxy
    rw [(hd x).deriv,(hd y).deriv]
    have hm : μ.real (Iio x)≤μ.real (Iio y) := measureReal_mono (fun z hz=>hz.trans_le hxy)
    exact mul_le_mul_of_nonneg_left (by linarith) P.hs.le
  have hmA : μ.real (Iio P.a)=0 := by
    have hh : μ (Iio P.a)=0 := by
      have he : ∀ᵐ z∂μ,¬z∈Iio P.a := hμ.mono fun z hz=>not_lt_of_ge hz.1
      rwa [ae_iff,show {z : ℝ | ¬¬z∈Iio P.a}=Iio P.a by ext; simp] at he
    simp [Measure.real,hh]
  have hmB : μ.real (Iio P.b)=1 := by
    have hne : ∀ᵐ z∂μ,z≠P.b := by rw [ae_iff]; simp
    have hh : μ (Iio P.b)=μ univ := by
      apply measure_congr
      filter_upwards [hμ,hne] with z hz hne
      apply propext
      change z<P.b ↔ z∈univ
      simp [lt_of_le_of_ne hz.2 hne]
    simp [Measure.real,hh]
  refine ⟨(hmono.convexOn_univ_of_deriv hdiff).subset (subset_univ _) (I_convex P),hdiff.differentiableOn,?_,?_⟩
  · change derivWithin f (I P) P.a= -P.s
    rw [(hd P.a).hasDerivWithinAt.derivWithin (I_unique P _ (I_a P)),hmA]
    ring
  · change derivWithin f (I P) P.b=P.s
    rw [(hd P.b).hasDerivWithinAt.derivWithin (I_unique P _ (I_b P)),hmB]
    ring

noncomputable def densityMeasure (ρ : ℝ→ℝ) : Measure ℝ :=
    volume.withDensity (fun x=>ENNReal.ofReal (ρ x))

theorem density_measure_real (ρ : ℝ→ℝ) (hρ : Continuous ρ) (hn : ∀ x,0≤ρ x)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (densityMeasure ρ).real S = ∫ x in S,ρ x := by
  unfold densityMeasure Measure.real
  rw [withDensity_apply _ hS,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hρ.aestronglyMeasurable]

theorem densityMeasure_prob (ρ : ℝ→ℝ) (hρ : Continuous ρ) (hn : ∀ x,0≤ρ x)
    (hi : Integrable ρ volume) (h1 : ∫ x,ρ x=1) : IsProbabilityMeasure (densityMeasure ρ) := by
  constructor
  have hfinite := (hasFiniteIntegral_iff_ofReal (ae_of_all volume hn)).mp hi.2
  have hmass : (densityMeasure ρ) univ ≠∞ := by
    unfold densityMeasure
  -- the density is the nonnegative real density lifted to ENNReal
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact ne_of_lt hfinite
  have he := density_measure_real ρ hρ hn MeasurableSet.univ
  rw [Measure.restrict_univ,h1] at he
  rw [← ENNReal.ofReal_toReal hmass]
  change ENNReal.ofReal ((densityMeasure ρ).real univ)=1
  rw [he,ENNReal.ofReal_one]

theorem densityMeasure_null (ρ : ℝ→ℝ) : NullSingletonClass (densityMeasure ρ) := by
  constructor
  intro t
  unfold densityMeasure
  -- the density is the nonnegative real density lifted to ENNReal
  rw [withDensity_apply _ (measurableSet_singleton _),Measure.restrict_singleton,measure_singleton,zero_smul,lintegral_zero_measure]

theorem densityMeasure_carried (P : Data) (ρ : ℝ→ℝ) (hρ : Continuous ρ)
    (hs : support ρ⊆Ioo P.a P.b) :
    ∀ᵐ t∂densityMeasure ρ,t∈I P := by
  unfold densityMeasure
  -- the density is the nonnegative real density lifted to ENNReal
  change ∀ᵐ t∂volume.withDensity (ENNReal.ofReal ∘ ρ),t∈I P
  rw [ae_withDensity_iff (ENNReal.measurable_ofReal.comp hρ.measurable)]
  exact ae_of_all _ fun t ht=>Ioo_subset_Icc_self (hs (fun h=>ht (by simp [Function.comp_def,h])))

theorem density_cdf_interval (P : Data) (ρ : ℝ→ℝ) (hρ : Continuous ρ) (hn : ∀ x,0≤ρ x)
    (hs : support ρ⊆Ioo P.a P.b) {t : ℝ} (ht : t∈I P) :
    (densityMeasure ρ).real (Iio t)=∫ x in P.a..t,ρ x := by
  rw [density_measure_real ρ hρ hn measurableSet_Iio,intervalIntegral.integral_of_le ht.1,
    ← integral_indicator measurableSet_Iio,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  have hne : ∀ᵐ x∂volume,x≠t := by rw [ae_iff]; simp
  filter_upwards [hne] with x hx
  by_cases h : x∈Iio t
  · by_cases hA : P.a<x
    · have hmem : x∈Ioc P.a t := ⟨hA,h.le⟩
      simp [h,hmem]
    · have h0 : ρ x=0 := by
        by_contra hn0
        exact hA (hs hn0).1
      rw [Set.indicator_of_mem h]
      have hnmem : x∉Ioc P.a t := fun hx=>hA hx.1
      rw [Set.indicator_of_notMem hnmem,h0]
  · have hh : x∉Ioc P.a t := fun hh=>h (lt_of_le_of_ne hh.2 hx)
    simp [h,hh]

theorem density_primitive_smooth (ρ : ℝ→ℝ) (hρ : ContDiff ℝ (↑(⊤ : ℕ∞)) ρ) (a : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t=>∫ x in a..t,ρ x) := by
  rw [contDiff_infty_iff_deriv]
  have hd (t : ℝ) : HasDerivAt (fun t=>∫ x in a..t,ρ x) (ρ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hρ.continuous.intervalIntegrable _ _)
      hρ.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hρ.continuous.continuousAt
  refine ⟨fun t=>(hd t).differentiableAt,?_⟩
  rw [show deriv (fun t=>∫ x in a..t,ρ x)=ρ from funext fun t=>(hd t).deriv]
  exact hρ

theorem smooth_density_converse (P : Data) (ρ : ℝ→ℝ) (hρ : ContDiff ℝ (↑(⊤ : ℕ∞)) ρ)
    (hn : ∀ x,0≤ρ x) (hi : Integrable ρ volume) (h1 : ∫ x,ρ x=1)
    (hs : support ρ⊆Ioo P.a P.b) (c : ℝ) :
    CInfAdmissible P (fun t=>c+P.s*absAvg (densityMeasure ρ) t) := by
  letI := densityMeasure_prob ρ hρ.continuous hn hi h1
  letI := densityMeasure_null ρ
  have hμ := densityMeasure_carried P ρ hρ.continuous hs
  have had := curvature_converse P hμ c
  refine ⟨had,?_⟩
  rw [contDiffOn_infty_iff_derivWithin (I_unique P)]
  refine ⟨had.2.1,?_⟩
  have hF := density_primitive_smooth ρ hρ P.a
  have hC : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t=>P.s*(2*(∫ x in P.a..t,ρ x)-1)) :=
    contDiff_const.mul ((contDiff_const.mul hF).sub contDiff_const)
  apply hC.contDiffOn.congr
  intro t ht
  have hd := ((absAvg_hasDeriv P hμ t).const_mul P.s).const_add c
  rw [hd.hasDerivWithinAt.derivWithin (I_unique P t ht),density_cdf_interval P ρ hρ.continuous hn hs ht]

#print axioms cinf_D_closure
#print axioms cinf_upper_infimum
#print axioms smooth_density_converse
end KDC
