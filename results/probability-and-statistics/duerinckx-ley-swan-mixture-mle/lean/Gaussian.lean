import ScaleMix
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal Interval

namespace DLS
noncomputable section
set_option maxHeartbeats 1500000

def normalConst : ℝ := 1/Real.sqrt (2*Real.pi)
def normalBase (x : ℝ) : ℝ := normalConst*Real.exp (-(x^2/2))
def gauss (v x : ℝ) : ℝ := scaleKernel normalBase (Real.sqrt v) x
lemma normalConst_pos : 0<normalConst := by
  unfold normalConst
  exact div_pos zero_lt_one (Real.sqrt_pos.2 (by positivity [Real.pi_pos]))
lemma normalBase_pos (x : ℝ) : 0<normalBase x := mul_pos normalConst_pos (Real.exp_pos _)
lemma normalBase_cont : Continuous normalBase :=
  continuous_const.mul (Real.continuous_exp.comp ((continuous_id.pow 2).div_const 2).neg)
lemma normalBase_le (x : ℝ) : normalBase x≤normalConst := by
  unfold normalBase
  have H := Real.exp_le_one_iff.mpr (show -(x^2/2)≤0 by linarith [sq_nonneg x])
  exact (mul_le_mul_of_nonneg_left H normalConst_pos.le).trans_eq (mul_one _)
lemma normalBase_density : Density normalBase := by
  have e : normalBase=(fun x : ℝ => normalConst*Real.exp (-(1/2:ℝ)*x^2)) := by funext x; unfold normalBase; congr 1; congr 1; ring
  refine ⟨?_,?_,normalBase_pos⟩
  · rw [e]; exact (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)).const_mul _
  · rw [e,integral_const_mul,integral_gaussian]
    unfold normalConst
    have H : Real.pi/(1/2:ℝ)=2*Real.pi := by ring
    rw [H]
    exact one_div_mul_cancel (Real.sqrt_pos.2 (by positivity [Real.pi_pos])).ne'
lemma exp_quad_bound {y : ℝ} (hy : 0<y) : y*Real.exp (-(y^2/2))≤1 := by
  have h0 : y≤y^2/2+1 := by nlinarith [sq_nonneg (y-1)]
  have H := h0.trans (Real.add_one_le_exp (y^2/2))
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
  exact H
lemma exp_quad_inv_bound {y : ℝ} (hy : 0<y) : y*Real.exp (-(y^2/2))≤2/y := by
  have H : y^2/2≤Real.exp (y^2/2) := by linarith [Real.add_one_le_exp (y^2/2)]
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) hy]
  linarith
lemma normalBase_vanish : Vanishes normalBase := by
  intro ε he
  let R := 1+2*normalConst/ε
  refine ⟨R,by dsimp [R]; positivity [normalConst_pos],?_⟩
  intro x hx
  have hR : 1<R := by
    dsimp [R]
    have h : 0<2*normalConst/ε := div_pos (mul_pos (by norm_num) normalConst_pos) he
    linarith
  have hx0 : 0 < |x| := by linarith
  have hx2 : 2*normalConst/ε ≤ x^2 := by
    have H : |x|≤x^2 := by rw [← sq_abs]; nlinarith [mul_nonneg (show 0≤|x| by positivity) (show 0≤|x|-1 by linarith)]
    dsimp [R] at hx; linarith
  rw [abs_of_pos (normalBase_pos x)]
  unfold normalBase
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have H := Real.add_one_le_exp (x^2/2)
  have hh := (div_le_iff₀ he).mp hx2
  nlinarith [mul_le_mul_of_nonneg_left H he.le]
lemma gauss_eq_formula {v : ℝ} (hv : 0<v) (x : ℝ) :
    gauss v x=(1/Real.sqrt (2*Real.pi*v))*Real.exp (-(x^2/(2*v))) := by
  unfold gauss scaleKernel normalBase normalConst
  rw [Real.sqrt_mul (show 0≤2*Real.pi by positivity [Real.pi_pos])]
  have hs : Real.sqrt v≠0 := (Real.sqrt_pos.2 hv).ne'
  have he : (x/Real.sqrt v)^2/2=x^2/(2*v) := by rw [div_pow,Real.sq_sqrt hv.le]; ring
  rw [he]; ring
lemma gauss_pos {v : ℝ} (hv : 0<v) (x : ℝ) : 0<gauss v x :=
  mul_pos (div_pos zero_lt_one (Real.sqrt_pos.2 hv)) (normalBase_pos _)
lemma gauss_density {v : ℝ} (hv : 0<v) : Density (gauss v) := by
  change Density (fun x => scaleKernel normalBase (Real.sqrt v) x)
  unfold scaleKernel
  simpa using location_scale_density normalBase normalBase_density 0 (Real.sqrt v) (Real.sqrt_pos.2 hv)
lemma gauss_cont (v : ℝ) : Continuous (gauss v) :=
  continuous_const.mul (normalBase_cont.comp (continuous_id.div_const _))
lemma gauss_meas : Measurable (Function.uncurry gauss) :=
  (measurable_const.div (Real.continuous_sqrt.measurable.comp measurable_fst)).mul
    (normalBase_cont.measurable.comp (measurable_snd.div (Real.continuous_sqrt.measurable.comp measurable_fst)))
lemma gauss_bound {v : ℝ} (hv : 0<v) (x : ℝ) : gauss v x ≤ normalConst/Real.sqrt v := by
  unfold gauss scaleKernel
  have H := normalBase_le (x/Real.sqrt v)
  have K := mul_le_mul_of_nonneg_left H (div_nonneg zero_le_one (Real.sqrt_nonneg v))
  linarith [show 1/Real.sqrt v*normalConst=normalConst/Real.sqrt v by ring]
lemma gauss_away_bound {v x : ℝ} (hv : 0<v) (hx : x≠0) : gauss v x ≤ normalConst/|x| := by
  let y := |x|/Real.sqrt v
  have hy : 0<y := div_pos (abs_pos.mpr hx) (Real.sqrt_pos.2 hv)
  have he : (x/Real.sqrt v)^2=y^2 := by dsimp [y]; rw [div_pow,div_pow,sq_abs]
  unfold gauss scaleKernel normalBase
  rw [he]
  have H := mul_le_mul_of_nonneg_left (exp_quad_bound hy) (div_nonneg normalConst_pos.le (abs_nonneg x))
  have e : normalConst/|x| *(y*Real.exp (-(y^2/2))) =
      1/Real.sqrt v*(normalConst*Real.exp (-(y^2/2))) := by
    dsimp [y]; field_simp [hx,(Real.sqrt_pos.2 hv).ne',abs_ne_zero.mpr hx] <;> ring
  rw [e,mul_one] at H; exact H
def invMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (v : Ω→ℝ) : ℝ≥0∞ :=
  ∫⁻ a, ENNReal.ofReal (1/Real.sqrt (v a)) ∂μ
def gaussianMix {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (v : Ω→ℝ) (x : ℝ) : ℝ≥0∞ :=
  extendedMixture μ (fun a x => gauss (v a) x) x
def gaussianMixReal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (v : Ω→ℝ) (x : ℝ) : ℝ :=
  mixture μ (fun a x=>gauss (v a) x) x
lemma gaussian_mix_meas {Ω : Type*} [MeasurableSpace Ω] (v : Ω→ℝ) (hv : Measurable v) :
    Measurable (Function.uncurry (fun a x=>gauss (v a) x)) :=
  gauss_meas.comp ((hv.comp measurable_fst).prodMk measurable_snd)
lemma gaussian_mix_away_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Ω→ℝ) (hv : Measurable v) (hvp : ∀ a, 0<v a) {x : ℝ} (hx : x≠0) :
    Integrable (fun a=>gauss (v a) x) μ := by
  apply (integrable_const (normalConst/|x|)).mono'
    ((gaussian_mix_meas v hv).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun a=>by change ‖gauss (v a) x‖ ≤ _; rw [Real.norm_eq_abs,abs_of_pos (gauss_pos (hvp a) x)]; exact gauss_away_bound (hvp a) hx)
theorem gaussian_mix_away {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Ω→ℝ) (hv : Measurable v) (hvp : ∀ a, 0<v a) {x : ℝ} (hx : x≠0) :
    0<gaussianMix μ v x ∧ gaussianMix μ v x<∞ ∧
    gaussianMix μ v x=ENNReal.ofReal (gaussianMixReal μ v x) ∧ ContinuousAt (gaussianMixReal μ v) x := by
  have hi := gaussian_mix_away_integrable μ v hv hvp hx
  have he : gaussianMix μ v x=ENNReal.ofReal (gaussianMixReal μ v x) :=
    (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun a=>(gauss_pos (hvp a) x).le))).symm
  have hp : 0<gaussianMixReal μ v x := by
    unfold gaussianMixReal mixture
    rw [integral_pos_iff_support_of_nonneg (fun a=>(gauss_pos (hvp a) x).le) hi]
    have H : Function.support (fun a=>gauss (v a) x)=univ := by ext a; simp [Function.support,(gauss_pos (hvp a) x).ne']
    simp [H]
  refine ⟨by rw [he]; exact ENNReal.ofReal_pos.mpr hp, by rw [he]; exact ENNReal.ofReal_lt_top, he,?_⟩
  unfold ContinuousAt gaussianMixReal mixture
  have hev : ∀ᶠ y : ℝ in 𝓝 x, |x|/2≤|y| := by
    have hh : ∀ᶠ y : ℝ in 𝓝 x, |x|/2 < |y| := continuousAt_const.eventually_lt continuous_abs.continuousAt (by linarith [abs_pos.mpr hx])
    exact hh.mono fun y hy=>hy.le
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>normalConst/(|x|/2))
  · exact Filter.Eventually.of_forall (fun z=>
      ((gaussian_mix_meas v hv).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
  · filter_upwards [hev] with y hy
    refine Filter.Eventually.of_forall (fun a=>?_ )
    have hy0 : 0 < |y| := by linarith [abs_pos.mpr hx]
    have H := gauss_away_bound (hvp a) (abs_pos.mp hy0)
    rw [Real.norm_eq_abs,abs_of_pos (gauss_pos (hvp a) y)]
    exact H.trans (div_le_div_of_nonneg_left normalConst_pos.le (by positivity) hy)
  · exact integrable_const _
  · exact Filter.Eventually.of_forall (fun a=>(gauss_cont (v a)).continuousAt)
lemma gaussian_mix_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (v : Ω→ℝ) (hv : Measurable v) :
    gaussianMix μ v 0=ENNReal.ofReal normalConst*invMoment μ v := by
  unfold gaussianMix extendedMixture invMoment
  have H (a : Ω) : gauss (v a) 0=normalConst*(1/Real.sqrt (v a)) := by
    unfold gauss scaleKernel normalBase; simp; ring
  simp_rw [H,ENNReal.ofReal_mul normalConst_pos.le]
  have hm : Measurable (fun a => ENNReal.ofReal (1/Real.sqrt (v a))) := (measurable_const.div (Real.continuous_sqrt.measurable.comp hv)).ennreal_ofReal
  exact lintegral_const_mul _ hm
theorem gaussian_mix_zero_threshold {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (v : Ω→ℝ) (hv : Measurable v) :
    gaussianMix μ v 0=∞ ↔ invMoment μ v=∞ := by
  rw [gaussian_mix_zero μ v hv]
  rw [ENNReal.mul_eq_top]
  simp [ENNReal.ofReal_eq_zero,not_le.mpr normalConst_pos]
theorem gaussian_mix_finite_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Ω→ℝ) (hv : Measurable v) (hvp : ∀ a, 0<v a) (hm : invMoment μ v<∞) :
    Density (gaussianMixReal μ v) ∧ Continuous (gaussianMixReal μ v) ∧ Vanishes (gaussianMixReal μ v) ∧
    ∀ x, gaussianMix μ v x=ENNReal.ofReal (gaussianMixReal μ v x) := by
  have hi : Integrable (fun a=>1/Real.sqrt (v a)) μ := by
    refine ⟨(measurable_const.div (Real.continuous_sqrt.measurable.comp hv)).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun a=>div_nonneg zero_le_one (Real.sqrt_nonneg _)))]
    exact hm
  have H := location_scale_mixture μ normalBase normalBase_density normalBase_cont normalBase_vanish
    (fun _=>0) (fun a=>Real.sqrt (v a)) measurable_const (Real.continuous_sqrt.measurable.comp hv)
    (fun a=>Real.sqrt_pos.2 (hvp a)) hi
  refine ⟨?_,?_,?_,?_⟩
  · change Density (mixture μ (fun a x => 1/Real.sqrt (v a)*normalBase (x/Real.sqrt (v a))))
    simpa using H.1
  · change Continuous (mixture μ (fun a x => 1/Real.sqrt (v a)*normalBase (x/Real.sqrt (v a))))
    simpa using H.2.1
  · change Vanishes (mixture μ (fun a x => 1/Real.sqrt (v a)*normalBase (x/Real.sqrt (v a))))
    simpa using H.2.2
  · intro x
    have hI : Integrable (fun a=>gauss (v a) x) μ := by
      apply (hi.const_mul normalConst).mono'
        ((gaussian_mix_meas v hv).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      refine Filter.Eventually.of_forall (fun a=>?_ )
      change ‖gauss (v a) x‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_pos (gauss_pos (hvp a) x)]
      simpa [div_eq_mul_inv] using gauss_bound (hvp a) x
    exact (ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall (fun a=>(gauss_pos (hvp a) x).le))).symm
lemma normalLog_vanish {k : ℕ} (σ : Fin k→ℝ) (hσ : ∀ i, |σ i|=1) (i : Fin k) :
    Vanishes (SignDensity σ normalBase i) := by
  intro ε he
  let R := 1+2*normalConst/ε
  have hR : 0<R := by dsimp [R]; positivity [normalConst_pos]
  refine ⟨R,hR,?_⟩
  intro z hz
  have hs : (σ i)^2=1 := by rw [← sq_abs,hσ]; ring
  have e : SignDensity σ normalBase i z =
      normalConst*(Real.exp z*Real.exp (-((Real.exp z)^2/2))) := by
    unfold SignDensity normalBase
    rw [mul_pow,hs,one_mul]; ring
  rw [e,abs_of_pos (mul_pos normalConst_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)))]
  have h1 : normalConst*(Real.exp z*Real.exp (-((Real.exp z)^2/2))) ≤ normalConst*Real.exp z := by
    have h := Real.exp_le_one_iff.mpr (show -((Real.exp z)^2/2)≤0 by linarith [sq_nonneg (Real.exp z)])
    have H := mul_le_mul_of_nonneg_left h (Real.exp_pos z).le
    exact mul_le_mul_of_nonneg_left (H.trans_eq (mul_one _)) normalConst_pos.le
  have h2 := mul_le_mul_of_nonneg_left (exp_quad_inv_bound (Real.exp_pos z)) normalConst_pos.le
  have hRbig : 2*normalConst/ε≤|z| := by dsimp [R] at hz; linarith
  by_cases hz0 : 0≤z
  · have H := Real.add_one_le_exp z
    rw [abs_of_nonneg hz0] at hRbig
    have htop : normalConst*(2/Real.exp z)≤ε := by
      rw [← mul_div_assoc,div_le_iff₀ (Real.exp_pos _)]
      have h := (div_le_iff₀ he).mp hRbig
      nlinarith [mul_le_mul_of_nonneg_left H he.le]
    exact h2.trans htop
  · have H := Real.add_one_le_exp (-z)
    rw [abs_of_nonpos (le_of_not_ge hz0)] at hRbig
    have htop : normalConst*Real.exp z≤ε := by
      have e : Real.exp z=(Real.exp (-z))⁻¹ := by rw [Real.exp_neg,inv_inv]
      rw [e,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
      have h := (div_le_iff₀ he).mp hRbig
      nlinarith [normalConst_pos,mul_le_mul_of_nonneg_left H he.le]
    exact h1.trans htop
theorem gaussian_mix_log_regular {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Ω→ℝ) (hv : Measurable v) (hvp : ∀ a, 0<v a) {k : ℕ} (σ : Fin k→ℝ) (hσ : ∀ i, |σ i|=1) :
    ∀ i : Fin k, (∀ z, 0<SignDensity σ (gaussianMixReal μ v) i z) ∧
      Continuous (SignDensity σ (gaussianMixReal μ v) i) ∧ Vanishes (SignDensity σ (gaussianMixReal μ v) i) := by
  intro i
  have H := scale_mixture_log_regular μ σ normalBase normalBase_cont.measurable
    (fun i z=>mul_pos (Real.exp_pos _) (normalBase_pos _))
    (fun i=>Real.continuous_exp.mul (normalBase_cont.comp (continuous_const.mul Real.continuous_exp)))
    (normalLog_vanish σ hσ) (fun a=>Real.sqrt (v a)) (Real.continuous_sqrt.measurable.comp hv)
    (fun a=>Real.sqrt_pos.2 (hvp a)) i
  exact ⟨H.1,H.2.1,H.2.2.1⟩
theorem gaussian_mix_total_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Ω→ℝ) (hv : Measurable v) (hvp : ∀ a, 0<v a) :
    ∫⁻ x, gaussianMix μ v x = 1 := by
  unfold gaussianMix extendedMixture
  let f : Ω×ℝ→ℝ≥0∞ := fun p=>ENNReal.ofReal (gauss (v p.1) p.2)
  have hm : Measurable f := (gaussian_mix_meas v hv).ennreal_ofReal
  calc
    (∫⁻ x, ∫⁻ a, ENNReal.ofReal (gauss (v a) x) ∂μ) = ∫⁻ p, f p ∂(μ.prod volume) :=
      (lintegral_prod_symm (μ:=μ) (ν:=volume) f hm.aemeasurable).symm
    _ = ∫⁻ a, (∫⁻ x : ℝ, ENNReal.ofReal (gauss (v a) x)) ∂μ :=
      lintegral_prod (μ:=μ) (ν:=volume) f hm.aemeasurable
    _ = 1 := by
      have H (a : Ω) : (∫⁻ x, ENNReal.ofReal (gauss (v a) x))=1 := by
        have H := ofReal_integral_eq_lintegral_ofReal (gauss_density (hvp a)).1
          (Filter.Eventually.of_forall (fun x=>(gauss_pos (hvp a) x).le))
        rw [(gauss_density (hvp a)).2.1] at H
        simpa using H.symm
      simp only [H,lintegral_const,measure_univ,mul_one]

#print axioms gaussian_mix_away
#print axioms gaussian_mix_zero_threshold
#print axioms gaussian_mix_finite_moment
#print axioms gaussian_mix_log_regular
#print axioms gaussian_mix_total_mass
end
end DLS
