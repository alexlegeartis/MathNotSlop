import FinePartitions
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Topology Interval
namespace KDC

noncomputable def center : ℝ := 3/4

theorem center_in : center∈Ioo base.a base.b := by norm_num [center,base]

noncomputable def testHinge (n : ℕ) := approx base center (eps n)

theorem testHinge_admissible (n : ℕ) : Admissible base (testHinge n) :=
    (approx_admissible base center (eps_pos n)).1

noncomputable def smoothData (n : ℕ) : Data where
  a := base.a
  b := base.b
  s := base.s
  hab := base.hab
  hs := base.hs
  ν := eta base (testHinge n) (testHinge_admissible n)
  finite := inferInstance
  carried := eta_carried base (testHinge n) (testHinge_admissible n)
  mass_pos := by simp [Measure.real]

instance (n : ℕ) : IsProbabilityMeasure (smoothData n).ν := by unfold smoothData; infer_instance
instance (n : ℕ) : NullSingletonClass (smoothData n).ν := by unfold smoothData; infer_instance
theorem smoothData_mass (n : ℕ) : M (smoothData n)=1 := by simp [M,Measure.real]

theorem smoothData_cdf (n : ℕ) {x : ℝ} (hx : x∈I base) :
    (smoothData n).ν.real (Iic x)=(approxSlope base center (eps n) x+base.s)/(2*base.s) := by
  change (eta base (testHinge n) (testHinge_admissible n)).real (Iic x)=_
  rw [measureReal_Iic_eq_Iio (measure_singleton x),eta_cdf]
  unfold cdf
  rw [clippedDeriv_eq base _ hx]
  unfold testHinge
  rw [(approx_deriv base center (eps_pos n) x).hasDerivWithinAt.derivWithin (I_unique base x hx)]

theorem smooth_cumulative_eq (n : ℕ) {x : ℝ} (hx : x∈I base) :
    cumulative (smoothData n) x=(approxSlope base center (eps n) x+base.s)/(2*base.s) := by
  change (if x≤base.a then 0 else (smoothData n).ν.real (Iic x))=_
  by_cases h : x≤base.a
  · have he : x=base.a := le_antisymm h hx.1
    rw [if_pos h,he,approxSlope_a,neg_add_cancel,zero_div]
  · rw [if_neg h,smoothData_cdf n hx]

theorem smooth_cumulative (n : ℕ) :
    ContDiffOn ℝ ⊤ (cumulative (smoothData n)) (I (smoothData n)) := by
  have hh : ContDiff ℝ ⊤ (deriv (testHinge n)) := by
    exact (approx_globalSmooth base center (eps_pos n)).deriv'
  have he : deriv (testHinge n)=approxSlope base center (eps n) := by
    funext x
    exact (approx_deriv base center (eps_pos n) x).deriv
  rw [he] at hh
  have hg : ContDiff ℝ ⊤ (fun x=>(approxSlope base center (eps n) x+base.s)/(2*base.s)) :=
    (hh.add contDiff_const).div_const _
  exact hg.contDiffOn.congr fun x hx=>(smooth_cumulative_eq n hx)

theorem smooth_cdf_left (x : ℝ) (hx : x∈I base) (hxc : x<center) :
    Tendsto (fun n=>(smoothData n).ν.real (Iic x)) atTop (𝓝 0) := by
  have hh := approxSlope_limit base center_in (ne_of_lt hxc)
  simp [signK,not_lt_of_ge hxc.le] at hh
  have h := (hh.add (tendsto_const_nhds (x:=base.s))).div_const (2*base.s)
  simp_rw [smoothData_cdf _ hx]
  simpa using h

theorem smooth_cdf_right (x : ℝ) (hx : x∈I base) (hxc : center<x) :
    Tendsto (fun n=>(smoothData n).ν.real (Ici x)) atTop (𝓝 0) := by
  have hh := approxSlope_limit base center_in (ne_of_gt hxc)
  simp [signK,hxc] at hh
  have h := (hh.add (tendsto_const_nhds (x:=base.s))).div_const (2*base.s)
  have he (n : ℕ) : (smoothData n).ν.real (Ici x)=1-(approxSlope base center (eps n) x+base.s)/(2*base.s) := by
    rw [← compl_Iio,measureReal_compl measurableSet_Iio,← measureReal_Iic_eq_Iio (measure_singleton x),smoothData_cdf n hx]
    simp [Measure.real]
  simp_rw [he]
  have h' := (tendsto_const_nhds (x:=(1:ℝ))).sub h
  convert h' using 1
  norm_num [base]

theorem smooth_integral_limit {g : ℝ→ℝ} (hg : ContinuousOn g (I base)) :
    Tendsto (fun n=>∫ x,g x ∂(smoothData n).ν) atTop (𝓝 (g center)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((I_compact base).uniformContinuousOn_of_continuous hg) (ε/2) (by linarith)
  let r := min (δ/2) (1/8)
  have hr : 0<r := lt_min (by linarith) (by norm_num)
  have hrδ : r<δ := (min_le_left _ _).trans_lt (by linarith)
  have hr8 : r≤1/8 := min_le_right _ _
  let a' := center-r
  let b' := center+r
  have hA : a'∈I base := by
    change 0≤center-r ∧ center-r≤1
    unfold center
    constructor <;> linarith
  have hB : b'∈I base := by
    change 0≤center+r ∧ center+r≤1
    unfold center
    constructor <;> linarith
  have hAl : a'<center := by unfold a'; linarith
  have hBl : center<b' := by unfold b'; linarith
  obtain ⟨y,hy,hmax⟩ := (I_compact base).exists_isMaxOn (I_nonempty base) hg.norm
  let C := ‖g y‖+|g center|+1
  have hC : 0<C := by unfold C; positivity
  have hv := ((smooth_cdf_left a' hA hAl).add (smooth_cdf_right b' hB hBl))
  have hsmall := ((tendsto_const_nhds (x:=C)).mul hv).eventually
    (gt_mem_nhds (show C*(0+0)<ε/2 by simpa using (half_pos hε)))
  filter_upwards [hsmall] with n hn
  let μ := (smoothData n).ν
  have hμ : ∀ᵐ t∂μ,t∈I base := (smoothData n).carried
  have hi : Integrable g μ := carried_continuous_integrable base.hab.le hμ hg
  have hi' : Integrable (fun t=>g t-g center) μ := hi.sub (integrable_const _)
  let F : ℝ→ℝ := fun t=>ε/2+(Iic a').indicator (fun _=>C) t+(Ici b').indicator (fun _=>C) t
  have hf : Integrable F μ := (integrable_const (ε/2)).add ((integrable_const C).indicator measurableSet_Iic) |>.add ((integrable_const C).indicator measurableSet_Ici)
  have hb : ∀ᵐ t∂μ,‖g t-g center‖≤F t := by
    filter_upwards [hμ] with t ht
    have hbound : ‖g t-g center‖≤C := by
      have hh := norm_sub_le (g t) (g center)
      have hm := hmax ht
      change ‖g t‖≤‖g y‖ at hm
      unfold C
      simp only [Real.norm_eq_abs] at hh hm ⊢
      linarith
    unfold F
    by_cases h1 : t≤a'
    · rw [Set.indicator_of_mem (show t∈Iic a' from h1)]
      by_cases h2 : b'≤t
      · rw [Set.indicator_of_mem (show t∈Ici b' from h2)]; linarith
      · rw [Set.indicator_of_notMem (show t∉Ici b' from h2)]; linarith
    · rw [Set.indicator_of_notMem (show t∉Iic a' from h1)]
      by_cases h2 : b'≤t
      · rw [Set.indicator_of_mem (show t∈Ici b' from h2)]; linarith
      · rw [Set.indicator_of_notMem (show t∉Ici b' from h2),add_zero,add_zero]
        have hdist : dist t center<δ := by
          rw [Real.dist_eq]
          have h1' : center-r<t := lt_of_not_ge h1
          have h2' : t<center+r := lt_of_not_ge h2
          exact (abs_lt.mpr ⟨(show -r<t-center by linarith),(show t-center<r by linarith)⟩).trans hrδ
        simpa [Real.norm_eq_abs,Real.dist_eq] using (hu t ht center (Ioo_subset_Icc_self center_in) hdist).le
  have hbound := (norm_integral_le_integral_norm (fun t=>g t-g center) (μ:=μ)).trans
    (integral_mono_ae hi'.norm hf hb)
  have hF : (∫ t,F t ∂μ)=ε/2+C*(μ.real (Iic a')+μ.real (Ici b')) := by
    unfold F
    rw [integral_add ((integrable_const _).add ((integrable_const _).indicator measurableSet_Iic)) ((integrable_const _).indicator measurableSet_Ici),
      integral_add (integrable_const _) ((integrable_const _).indicator measurableSet_Iic),
      integral_indicator_const _ measurableSet_Iic,integral_indicator_const _ measurableSet_Ici,integral_const_mass]
    simp [Measure.real,smul_eq_mul]
    ring
  rw [hF] at hbound
  have hdiff : (∫ t,g t-g center ∂μ)=(∫ t,g t ∂μ)-g center := by
    rw [integral_sub hi (integrable_const _),integral_const_mass]
    simp [Measure.real]
  rw [hdiff] at hbound
  rw [Real.dist_eq,← Real.norm_eq_abs]
  exact hbound.trans_lt (by linarith)

theorem smooth_D_limit {f : ℝ→ℝ} (hf : Admissible base f) :
    Tendsto (fun n=>D (smoothData n) f) atTop (𝓝 (D base f)) := by
  have hh := smooth_integral_limit hf.2.1.continuousOn
  have h : Tendsto (fun n=>D (smoothData n) f) atTop
      (𝓝 (f center-1/ell base*(∫ t,f t ∂lam base))) := by
    have hh' := hh.sub (tendsto_const_nhds (x:=1/ell base*(∫ t,f t ∂lam base)))
    simpa [D,smoothData_mass,show ∀ n,ell (smoothData n)=ell base from fun _=>rfl,
      show ∀ n,lam (smoothData n)=lam base from fun _=>rfl] using hh'
  have he : D base f=f center-1/ell base*(∫ t,f t ∂lam base) := by
    unfold D
    simp [base,M,Measure.real,center]
  rwa [he]

theorem smooth_lower_limit :
    Tendsto (fun n=>lower (smoothData n)) atTop (𝓝 (lower base)) := by
  have hg : ContinuousOn (hfun base) (I base) := by unfold hfun; fun_prop
  have hh := (tendsto_const_nhds (x:=-base.s)).mul (smooth_integral_limit hg)
  have he (n : ℕ) : lower (smoothData n)=-base.s*(∫ t,hfun base t ∂(smoothData n).ν) := rfl
  simp_rw [he]
  have he' : lower base=-base.s*hfun base center := by simp [lower,base,center]
  rwa [he']

theorem smooth_U_limit {f : ℝ→ℝ} (hf : Admissible base f) :
    Tendsto (fun n=>U (smoothData n) f) atTop (𝓝 (U base f)) := by
  have hg : ContinuousOn (fun t=>(t-mid base)*derivWithin f (I base) t) (I base) :=
    (continuous_id.sub continuous_const).continuousOn.mul (derivWithin_continuousOn base f hf)
  have hh := smooth_integral_limit hg
  have he : U base f=(center-mid base)*derivWithin f (I base) center := by simp [U,base,center]
  change Tendsto (fun n=>∫ t,(t-mid base)*derivWithin f (I base) t ∂(smoothData n).ν) atTop _
  rwa [he]

theorem smooth_integrator_lower_sharp (c : ℝ) (hc : c<1) :
    ∃ P : Data,∃ f : ℝ→ℝ,ContDiffOn ℝ ⊤ (cumulative P) (I P) ∧
      Admissible P f ∧ ContDiff ℝ ⊤ f ∧ D P f<c*lower45 P := by
  obtain ⟨f,hf,hsm,hh⟩ := historical_cor1_cor2_lower c hc
  unfold lower45 at hh
  rw [← lower_source_formula] at hh
  have hlim := ((tendsto_const_nhds (x:=c)).mul smooth_lower_limit).sub (smooth_D_limit hf)
  have he : 0<c*lower base-D base f := sub_pos.mpr hh
  obtain ⟨n,hn⟩ := (hlim.eventually (lt_mem_nhds he)).exists
  refine ⟨smoothData n,f,smooth_cumulative n,hf,hsm,?_⟩
  unfold lower45
  rw [← lower_source_formula]
  exact sub_pos.mp hn

theorem smooth_integrator_upper_sharp (c : ℝ) (hc : c<1) :
    ∃ P : Data,∃ f : ℝ→ℝ,ContDiffOn ℝ ⊤ (cumulative P) (I P) ∧
      Admissible P f ∧ ContDiff ℝ ⊤ f ∧ c*U P f<D P f ∧ c*upper46 P f<D P f := by
  obtain ⟨f,hf,hsm,hh,_⟩ := historical_cor1_cor2_upper c hc
  have hlim := (smooth_D_limit hf).sub ((tendsto_const_nhds (x:=c)).mul (smooth_U_limit hf))
  have he : 0<D base f-c*U base f := sub_pos.mpr hh
  obtain ⟨n,hn⟩ := (hlim.eventually (lt_mem_nhds he)).exists
  have hf' : Admissible (smoothData n) f := hf
  refine ⟨smoothData n,f,smooth_cumulative n,hf',hsm,sub_pos.mp hn,?_⟩
  unfold upper46
  rw [← upper_source_formula_smooth (smoothData n) hf' hsm]
  exact sub_pos.mp hn

#print axioms smooth_integral_limit
#print axioms smooth_integrator_lower_sharp
#print axioms smooth_integrator_upper_sharp
end KDC
