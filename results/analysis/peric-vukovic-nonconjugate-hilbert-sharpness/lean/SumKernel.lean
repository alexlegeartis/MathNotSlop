import Gaussian
import NotGauss
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
namespace PV
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal

noncomputable def sumK (s : ℝ) : Kernel := fun x y => e (-s*Real.log (x+y))

theorem sumK_formula (s : ℝ) {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    sumK s x y = powE (x+y) (-s) := (powE_log _ _ (add_pos hx hy)).symm

theorem sumK_homogeneous (s : ℝ) : Homogeneous s (sumK s) := by
  intro c x y hc hx hy
  unfold sumK
  rw [← mul_add,Real.log_mul hc.ne' (add_pos hx hy).ne',powE_log _ _ hc,← e_add]
  congr 1
  ring

theorem sumK_meas (s : ℝ) : Measurable (sumK s 1) := by
  unfold sumK
  apply e_measurable.comp
  fun_prop

theorem e_mono {u v : ℝ} (hh : u ≤ v) : e u ≤ e v :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hh)

theorem sumK_moment {s d : ℝ} (hs : 0<s) (hd1 : 1-s<d) (hd2 : d<1) :
    moment (sumK s) d ≠ ∞ := by
  unfold moment
  rw [exp_int]
  have hh (t : ℝ) : e t * (sumK s 1 (Real.exp t)*powE (Real.exp t) (-d)) =
      e (-s*Real.log (1+Real.exp t)+(1-d)*t) := by
    unfold sumK
    rw [powE_exp,← e_add,← e_add]
    congr 1
    ring
  simp_rw [hh]
  let g : ℝ → ℝ≥0∞ := fun t => e (-s*Real.log (1+Real.exp t)+(1-d)*t)
  change (∫⁻ t, g t) ≠ ∞
  have ha : 0<1-d := by linarith
  have hb : 1-d-s<0 := by linarith
  have hi := integrableOn_exp_mul_Iic ha 0
  have hj := integrableOn_exp_mul_Ioi hb 0
  have hif : (∫⁻ t in Set.Iic (0:ℝ), e ((1-d)*t)) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable (ae_of_all _ fun _ => Real.exp_nonneg _)).mpr hi
  have hjf : (∫⁻ t in Set.Ioi (0:ℝ), e ((1-d-s)*t)) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hj.aestronglyMeasurable (ae_of_all _ fun _ => Real.exp_nonneg _)).mpr hj
  have hleft : (∫⁻ t in Set.Iic (0:ℝ), g t) ≤ ∫⁻ t in Set.Iic (0:ℝ), e ((1-d)*t) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Iic] with t ht
    apply e_mono
    have hh := Real.log_nonneg (show 1 ≤ 1+Real.exp t by linarith [Real.exp_pos t])
    nlinarith [mul_nonneg hs.le hh]
  have hright : (∫⁻ t in Set.Ioi (0:ℝ), g t) ≤ ∫⁻ t in Set.Ioi (0:ℝ), e ((1-d-s)*t) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioi] with t ht
    apply e_mono
    have hh := Real.log_le_log (Real.exp_pos t) (show Real.exp t ≤ 1+Real.exp t by linarith)
    rw [Real.log_exp] at hh
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hh)]
  have he : (volume : Measure ℝ) = volume.restrict (Set.Iic 0) + volume.restrict (Set.Ioi 0) := by
    rw [← Set.compl_Iic,Measure.restrict_add_restrict_compl measurableSet_Iic]
  rw [he,lintegral_add_measure]
  exact (ENNReal.add_lt_top.mpr ⟨hleft.trans_lt hif.lt_top,hright.trans_lt hjf.lt_top⟩).ne

theorem sumK_OK {s : ℝ} (hs : 0<s) : KernelOK s (sumK s) :=
  ⟨sumK_homogeneous s,(sumK_meas s).aemeasurable,
   section_ne_zero_of_pointwise (fun _ => e_ne_zero _),fun _d hd1 hd2 => sumK_moment hs hd1 hd2⟩

theorem sum_h_formula (s l d t : ℝ) :
    h (sumK s) l d t = e (-(s*l)*Real.log (1+Real.exp t)+(l*(1-d))*t) := by
  unfold h sumK
  rw [e_rpow,← e_add]
  congr 1
  ring

theorem sum_h_not_gaussian {s l d : ℝ} (hs : 0<s) (hl : 0<l) :
    ¬ Gaussian (h (sumK s) l d) := by
  rintro ⟨A,a,b,hA,ha,he⟩
  let f : ℝ → ℝ≥0∞ := fun t => e (-(s*l)*Real.log (1+Real.exp t)+(l*(1-d))*t)
  let g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (A*Real.exp (-a*(t-b)^2))
  have hf : h (sumK s) l d = f := funext (sum_h_formula s l d)
  have he' : f =ᵐ[(volume : Measure ℝ)] g := by simpa [hf,g] using he
  have hfc : Continuous f := by
    apply Continuous.comp (ENNReal.continuous_ofReal.comp Real.continuous_exp)
    apply Continuous.add
    · apply Continuous.const_mul
      exact Continuous.log (continuous_const.add Real.continuous_exp) (fun t => ne_of_gt (by positivity))
    · fun_prop
  have hgc : Continuous g := ENNReal.continuous_ofReal.comp (by fun_prop)
  have heq : f=g := MeasureTheory.Measure.eq_of_ae_eq he' hfc hgc
  apply no_log_gauss (Real.log A) a b (l*(1-d)) (s*l) ha (by positivity)
  intro t
  have h1 := congrArg ENNReal.toReal (congrFun heq t)
  change (ENNReal.ofReal (Real.exp (-(s*l)*Real.log (1+Real.exp t)+(l*(1-d))*t))).toReal =
    (ENNReal.ofReal (A*Real.exp (-a*(t-b)^2))).toReal at h1
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _),ENNReal.toReal_ofReal (mul_nonneg hA.le (Real.exp_nonneg _))] at h1
  have h2 := congrArg Real.log h1
  rw [Real.log_exp,Real.log_mul hA.ne' (Real.exp_pos _).ne',Real.log_exp] at h2
  linarith

theorem sum_kernel_strict (Y : SharpYoungTheorem) (KS : ConvolutionTheorem)
    {p q s A1 A2 : ℝ} (hp : Params p q s A1 A2) :
    originalBest p q s A1 A2 (sumK s) <
      ENNReal.ofReal (factor p q)* L p q A2 (sumK s) := by
  have hs := hp.2.2.2.1
  let hk := sumK_OK hs
  have hbound := (exact_sharp_bound Y hk hp).1
  apply lt_of_le_of_ne hbound
  intro he
  have hga := (fixed_equality Y KS hk hp).mp he
  exact sum_h_not_gaussian hs (lam_range hp.1 hp.2.1 hp.2.2.1).1 hga

end PV
