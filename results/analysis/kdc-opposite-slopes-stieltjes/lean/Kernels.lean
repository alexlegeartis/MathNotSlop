import Basics

open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Topology Interval
namespace KDC

noncomputable def absAvg (μ : Measure ℝ) (t : ℝ) : ℝ := ∫ z,|t-z| ∂μ
noncomputable def signK (t z : ℝ) : ℝ := if z<t then 1 else -1

theorem abs_integrable (P : Data) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ z ∂μ,z∈I P) (t : ℝ) : Integrable (fun z=>|t-z|) μ :=
  carried_continuous_integrable P.hab.le hμ (by fun_prop)

theorem signK_measurable_pair : Measurable (fun x : ℝ×ℝ=>signK x.1 x.2) := by
  unfold signK
  exact measurable_const.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const

theorem signK_measurable (t : ℝ) : Measurable (signK t) := by
  unfold signK
  exact measurable_const.ite measurableSet_Iio measurable_const

theorem signK_abs (t z : ℝ) : |signK t z|=1 := by unfold signK; split <;> norm_num

theorem signK_integrable {μ : Measure ℝ} [IsFiniteMeasure μ] (t : ℝ) : Integrable (signK t) μ :=
  Integrable.of_bound (signK_measurable t).aestronglyMeasurable 1 (ae_of_all _ fun z=>by rw [Real.norm_eq_abs,signK_abs])

theorem signK_integral {μ : Measure ℝ} [IsProbabilityMeasure μ] (t : ℝ) :
    ∫ z,signK t z ∂μ = 2*μ.real (Iio t)-1 := by
  have he : signK t = fun z=> (Iio t).indicator (fun _=> (2:ℝ)) z - 1 := by
    funext z
    unfold signK
    by_cases h : z<t <;> norm_num [h]
  rw [he,integral_sub ((integrable_const (2:ℝ)).indicator measurableSet_Iio) (integrable_const _),
    integral_indicator_const _ measurableSet_Iio,integral_const]
  simp [smul_eq_mul,Measure.real,mul_comm]

theorem absK_lip (z : ℝ) : LipschitzWith 1 (fun t:ℝ=>|t-z|) := by
  apply LipschitzWith.of_dist_le_mul
  intro t u
  simp only [Real.dist_eq,NNReal.coe_one,one_mul]
  have h := abs_abs_sub_abs_le_abs_sub (t-z) (u-z)
  simpa only [sub_sub_sub_cancel_right] using h

theorem absAvg_continuous (P : Data) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ z ∂μ,z∈I P) : Continuous (absAvg μ) := by
  have hlip : LipschitzWith (μ.real univ).toNNReal (absAvg μ) := by
    apply LipschitzWith.of_dist_le_mul
    intro t u
    rw [Real.dist_eq,Real.toNNReal_of_nonneg measureReal_nonneg]
    unfold absAvg
    rw [← integral_sub (abs_integrable P hμ t) (abs_integrable P hμ u),← Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun z=>|t-z|-|u-z|) (C:=|t-u|)
      (ae_of_all _ fun z=>by
        rw [Real.norm_eq_abs]
        simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (t-z) (u-z))
    exact h.trans_eq (mul_comm _ _)
  exact hlip.continuous

theorem abs_hasDeriv (t z : ℝ) (hne : t≠z) :
    HasDerivAt (fun x:ℝ=>|x-z|) (signK t z) t := by
  by_cases h : z<t
  · rw [signK,if_pos h]
    apply ((hasDerivAt_id t).sub_const z).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with x hx
    exact abs_of_nonneg (sub_nonneg.mpr hx.le)
  · have hlt : t<z := lt_of_le_of_ne (le_of_not_gt h) hne
    rw [signK,if_neg h]
    apply (((hasDerivAt_id t).sub_const z).neg).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hlt] with x hx
    exact abs_of_nonpos (sub_nonpos.mpr hx.le)

theorem absAvg_hasDeriv (P : Data) {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : ∀ᵐ z ∂μ,z∈I P) (t : ℝ) :
    HasDerivAt (absAvg μ) (2*μ.real (Iio t)-1) t := by
  have hDiff : ∀ᵐ z ∂μ,HasDerivAt (fun x:ℝ=>|x-z|) (signK t z) t := by
    have hh : ∀ᵐ z∂μ,z≠t := by rw [ae_iff]; simp
    exact hh.mono fun z hz=>abs_hasDeriv _ _ (Ne.symm hz)
  have hlip : ∀ᵐ z ∂μ,LipschitzOnWith (Real.nnabs (1:ℝ)) (fun x:ℝ=>|x-z|) univ :=
    ae_of_all _ fun z=>by simpa using (absK_lip z).lipschitzOnWith (s:=univ)
  obtain ⟨_,h⟩ := hasDerivAt_integral_of_dominated_loc_of_lip (μ:=μ) (F:=fun x z:ℝ=>|x-z|)
    (F':=signK t) (bound:=fun _ : ℝ=>(1:ℝ)) (s:=univ) (x₀:=t)
    univ_mem (Eventually.of_forall fun x=>(by fun_prop : Continuous (fun z:ℝ=>|x-z|)).aestronglyMeasurable)
    (abs_integrable P hμ t) (signK_measurable t).aestronglyMeasurable hlip (integrable_const _) hDiff
  simpa only [absAvg,signK_integral] using! h

theorem abs_le_ell (P : Data) {t z : ℝ} (ht : t∈I P) (hz : z∈I P) : |t-z|≤ell P := by
  change t∈Icc P.a P.b at ht
  change z∈Icc P.a P.b at hz
  unfold ell
  exact abs_le.mpr ⟨by linarith [ht.1,hz.2],by linarith [ht.2,hz.1]⟩

theorem mid_abs_le (P : Data) {t : ℝ} (ht : t∈I P) : |t-mid P|≤ell P/2 := by
  change t∈Icc P.a P.b at ht
  unfold mid ell
  exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem carries_prod (P : Data) {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ t ∂μ,t∈I P) (hν : ∀ᵐ z ∂ν,z∈I P) :
    ∀ᵐ x ∂μ.prod ν,x.1∈I P ∧ x.2∈I P := by
  apply (Measure.ae_prod_iff_ae_ae (p:=fun x : ℝ×ℝ=>x.1∈I P ∧ x.2∈I P) (by
    change MeasurableSet ((Prod.fst ⁻¹' Icc P.a P.b) ∩ (Prod.snd ⁻¹' Icc P.a P.b))
    exact (measurableSet_Icc.preimage measurable_fst).inter (measurableSet_Icc.preimage measurable_snd))).mpr
  filter_upwards [hμ] with t ht
  exact hν.mono fun z hz=>⟨ht,hz⟩

theorem abs_prod_integrable (P : Data) {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ t ∂μ,t∈I P) (hν : ∀ᵐ z ∂ν,z∈I P) :
    Integrable (fun x : ℝ×ℝ=>|x.1-x.2|) (μ.prod ν) := by
  apply Integrable.of_bound (by fun_prop : Continuous (fun x:ℝ×ℝ=>|x.1-x.2|)).aestronglyMeasurable (ell P)
  filter_upwards [carries_prod P hμ hν] with x hx
  simpa only [Real.norm_eq_abs,abs_abs] using abs_le_ell P hx.1 hx.2

theorem sign_prod_integrable (P : Data) {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ t ∂μ,t∈I P) (hν : ∀ᵐ z ∂ν,z∈I P) :
    Integrable (fun x : ℝ×ℝ=>(x.1-mid P)*signK x.1 x.2) (μ.prod ν) := by
  refine Integrable.of_bound ((measurable_fst.sub measurable_const).mul signK_measurable_pair).aestronglyMeasurable (ell P/2) ?_
  filter_upwards [carries_prod P hμ hν] with x hx
  simpa [Real.norm_eq_abs,abs_mul,signK_abs] using mid_abs_le P hx.1

theorem H_continuous (P : Data) : Continuous (H P) := by
  have hh : Continuous (hfun P) := by unfold hfun; fun_prop
  -- The absolute-value integral may be transposed in the real argument.
  have he : H P = fun z=>P.s*(absAvg P.ν z-M P*hfun P z) := by
    funext z
    unfold H absAvg
    congr 2
    apply integral_congr_ae
    exact ae_of_all _ fun x=>abs_sub_comm x z
  rw [he]
  exact continuous_const.mul ((absAvg_continuous P (I_carried P)).sub (continuous_const.mul hh))

theorem atoms_countable (μ : Measure ℝ) [IsFiniteMeasure μ] :
    {z : ℝ | μ {z}≠0}.Countable := by
  have h := Measure.countable_meas_pos_of_disjoint_iUnion (μ:=μ) (As:=fun z:ℝ=>{z})
    (fun z=>measurableSet_singleton z) (fun x y hxy=>Set.disjoint_singleton.mpr hxy)
  simpa [pos_iff_ne_zero] using h

theorem atoms_ae_avoid (P : Data) {μ : Measure ℝ} [NullSingletonClass μ] :
    ∀ᵐ z∂μ,P.ν {z}=0 := by
  rw [ae_iff]
  exact (atoms_countable P.ν).measure_zero μ

end KDC
