import Representation
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Topology Interval
namespace KDC

noncomputable def G (P : Data) (z : ℝ) :=
  ((z-P.a)^2*P.ν.real (Ioi z)+(P.b-z)^2*P.ν.real (Iio z))/ell P

noncomputable def upperK (P : Data) (t z : ℝ) :=
  (t-mid P)*signK t z-|t-z|+hfun P z

theorem upperK_eq (P : Data) (t z : ℝ) :
    upperK P t z = if z<t then (z-P.a)^2/ell P else (P.b-z)^2/ell P := by
  unfold upperK signK hfun mid
  by_cases h : z<t
  · rw [if_pos h,if_pos h,abs_of_nonneg (sub_nonneg.mpr h.le)]
    unfold ell
    field_simp [ne_of_gt (sub_pos.mpr P.hab)]
    ring
  · rw [if_neg h,if_neg h,abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))]
    unfold ell
    field_simp [ne_of_gt (sub_pos.mpr P.hab)]
    ring

theorem upperK_integrable (P : Data) (z : ℝ) :
    Integrable (fun t=>upperK P t z) P.ν := by
  simp_rw [upperK_eq]
  refine Integrable.of_bound (measurable_const.ite measurableSet_Ioi measurable_const).aestronglyMeasurable (max |(z-P.a)^2/ell P| |(P.b-z)^2/ell P|) ?_
  exact ae_of_all _ fun t=>by
    rw [Real.norm_eq_abs]
    by_cases h : z<t
    · rw [if_pos h]; exact le_max_left _ _
    · rw [if_neg h]; exact le_max_right _ _

theorem measureReal_Iic_eq_Iio {μ : Measure ℝ} [IsFiniteMeasure μ] {z : ℝ}
    (hz : μ {z}=0) : μ.real (Iic z) = μ.real (Iio z) := by
  have he : Iic z = Iio z ∪ {z} := by ext x; simp [le_iff_lt_or_eq]
  rw [Measure.real,Measure.real,he,measure_union (by simp [Set.disjoint_singleton_right]) (measurableSet_singleton _),hz,add_zero]

theorem upperK_integral (P : Data) {z : ℝ} (hz : P.ν {z}=0) :
    (∫ t,upperK P t z ∂P.ν)=G P z := by
  have he : (fun t=>upperK P t z) =
      fun t => (Ioi z).indicator (fun _=> (z-P.a)^2/ell P) t +
        (Iic z).indicator (fun _=> (P.b-z)^2/ell P) t := by
    funext t
    rw [upperK_eq]
    by_cases h : z<t
    · simp [h,not_le_of_gt h]
    · simp [h,le_of_not_gt h]
  rw [he,integral_add ((integrable_const _).indicator measurableSet_Ioi) ((integrable_const _).indicator measurableSet_Iic),
    integral_indicator_const _ measurableSet_Ioi,integral_indicator_const _ measurableSet_Iic]
  change P.ν.real (Ioi z)*((z-P.a)^2/ell P) + P.ν.real (Iic z)*((P.b-z)^2/ell P)=_
  rw [measureReal_Iic_eq_Iio hz]
  unfold G
  ring

theorem U_representation (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) :
    U P f = P.s*(∫ z,∫ t,(t-mid P)*signK t z ∂P.ν ∂eta P f hf) := by
  unfold U
  have he : ∀ t∈I P,(t-mid P)*derivWithin f (I P) t =
    P.s*(∫ z,(t-mid P)*signK t z ∂eta P f hf) := by
    intro t ht
    rw [derivative_representation P f hf ht,integral_const_mul]
    ring
  rw [carried_integral_congr (I_carried P) he,integral_const_mul,
    integral_integral_swap (sign_prod_integrable P (I_carried P) (eta_carried P f hf))]

theorem upper_surplus_representation (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) :
    U P f - D P f = P.s*(∫ z,G P z ∂eta P f hf) := by
  rw [U_representation P f hf,D_representation P f hf]
  let μ := eta P f hf
  have h1 : Integrable (fun z=>∫ t,|t-z| ∂P.ν) μ :=
    (abs_prod_integrable P (I_carried P) (eta_carried P f hf)).integral_prod_right
  have h2 : Integrable (hfun P) μ :=
    carried_continuous_integrable P.hab.le (eta_carried P f hf) (by unfold hfun; fun_prop)
  have h3 : Integrable (fun z=>∫ t,(t-mid P)*signK t z ∂P.ν) μ :=
    (sign_prod_integrable P (I_carried P) (eta_carried P f hf)).integral_prod_right
  have he : (fun z=>∫ t,upperK P t z ∂P.ν) =
      fun z=>(∫ t,(t-mid P)*signK t z ∂P.ν)-(∫ t,|t-z| ∂P.ν)+M P*hfun P z := by
    funext z
    unfold upperK
    have hsign : Integrable (fun t=>(t-mid P)*signK t z) P.ν := by
      refine Integrable.of_bound ((measurable_id.sub measurable_const).mul (by
        unfold signK
        exact measurable_const.ite measurableSet_Ioi measurable_const)).aestronglyMeasurable (ell P/2) ?_
      filter_upwards [I_carried P] with t ht
      simpa [Real.norm_eq_abs,abs_mul,signK_abs] using mid_abs_le P ht
    have habs : Integrable (fun t=>|t-z|) P.ν :=
      carried_continuous_integrable P.hab.le (I_carried P) (by fun_prop)
    unfold M
    rw [← integral_const_mass (μ:=P.ν) (hfun P z),← integral_sub hsign habs]
    simpa only [Pi.sub_apply] using (integral_add (hsign.sub habs) (integrable_const (hfun P z)))
  have hfub : (∫ z,G P z ∂μ)=(∫ z,∫ t,upperK P t z ∂P.ν ∂μ) :=
    integral_congr_ae ((atoms_ae_avoid P (μ:=μ)).mono fun z hz=>(upperK_integral P hz).symm)
  have hh : (∫ z,∫ t,upperK P t z ∂P.ν ∂μ) =
      (∫ z,∫ t,(t-mid P)*signK t z ∂P.ν ∂μ)-(∫ z,∫ t,|t-z| ∂P.ν ∂μ)+M P*(∫ z,hfun P z ∂μ) := by
    rw [← integral_const_mul,← integral_sub h3 h1,he]
    simpa only [Pi.sub_apply] using (integral_add (h3.sub h1) (h2.const_mul (M P)))
  rw [hfub,hh]
  unfold H
  rw [integral_const_mul,integral_sub h1 (h2.const_mul _),integral_const_mul]
  ring

theorem G_integrable_eta (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) :
    Integrable (G P) (eta P f hf) := by
  have h1 : Integrable (fun z=>∫ t,|t-z| ∂P.ν) (eta P f hf) :=
    (abs_prod_integrable P (I_carried P) (eta_carried P f hf)).integral_prod_right
  have h2 : Integrable (hfun P) (eta P f hf) :=
    carried_continuous_integrable P.hab.le (eta_carried P f hf) (by unfold hfun; fun_prop)
  have h3 : Integrable (fun z=>∫ t,(t-mid P)*signK t z ∂P.ν) (eta P f hf) :=
    (sign_prod_integrable P (I_carried P) (eta_carried P f hf)).integral_prod_right
  apply ((h3.sub h1).add (h2.const_mul (M P))).congr
  filter_upwards [atoms_ae_avoid P (μ:=eta P f hf)] with z hz
  rw [← upperK_integral P hz]
  unfold upperK
  have hsign : Integrable (fun t=>(t-mid P)*signK t z) P.ν := by
    refine Integrable.of_bound ((measurable_id.sub measurable_const).mul (by
      unfold signK
      exact measurable_const.ite measurableSet_Ioi measurable_const)).aestronglyMeasurable (ell P/2) ?_
    filter_upwards [I_carried P] with t ht
    simpa [Real.norm_eq_abs,abs_mul,signK_abs] using mid_abs_le P ht
  have habs : Integrable (fun t=>|t-z|) P.ν :=
    carried_continuous_integrable P.hab.le (I_carried P) (by fun_prop)
  change (∫ t,(t-mid P)*signK t z ∂P.ν)-(∫ t,|t-z| ∂P.ν)+M P*hfun P z = _
  unfold M
  rw [← integral_const_mass (μ:=P.ν) (hfun P z),← integral_sub hsign habs]
  simpa only [Pi.sub_apply] using (integral_add (hsign.sub habs) (integrable_const (hfun P z))).symm

#print axioms upper_surplus_representation
end KDC
