import Scalar
namespace PV
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal

noncomputable def posVol : Measure ℝ := volume.restrict (Ioi 0)
noncomputable def e (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp t)
noncomputable def powE (x a : ℝ) : ℝ≥0∞ := ENNReal.ofReal (x^a)
noncomputable def lp (μ : Measure ℝ) (p : ℝ) (f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x, (f x)^p ∂μ)^(p⁻¹)

theorem e_ne_zero (t : ℝ) : e t ≠ 0 := by simp [e, Real.exp_pos]
theorem e_ne_top (t : ℝ) : e t ≠ ∞ := by simp [e]

@[simp] theorem e_zero : e 0 = 1 := by simp [e]
theorem e_add (u v : ℝ) : e (u+v) = e u * e v := by
  simp [e, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
theorem e_rpow (u a : ℝ) : (e u)^a = e (a*u) := by
  unfold e
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  congr 2
  ring
theorem powE_exp (t a : ℝ) : powE (Real.exp t) a = e (a*t) := by
  unfold powE e
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  congr 2
  ring
theorem powE_log (x a : ℝ) (hx : 0 < x) : powE x a = e (a*Real.log x) := by
  rw [← powE_exp (Real.log x) a, Real.exp_log hx]

theorem e_measurable : Measurable e := Real.continuous_exp.measurable.ennreal_ofReal

theorem exp_int (f : ℝ → ℝ≥0∞) :
    (∫⁻ x, f x ∂posVol) = ∫⁻ t, e t * f (Real.exp t) := by
  have hh := lintegral_image_eq_lintegral_abs_deriv_mul
    (s:=Set.univ) (f:=Real.exp) (f':=Real.exp) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn f
  simpa only [Set.image_univ, Real.range_exp, Measure.restrict_univ, abs_of_nonneg (Real.exp_nonneg _), posVol,e] using hh

-- Image of exp with its Jacobian density.
theorem exp_map_density : Measure.map Real.exp (volume.withDensity e) = posVol := by
  ext s hs
  rw [Measure.map_apply Real.continuous_exp.measurable hs, withDensity_apply _ (Real.continuous_exp.measurable hs)]
  have he := exp_int (s.indicator (fun _ => (1:ℝ≥0∞)))
  rw [lintegral_indicator hs] at he
  simp only [lintegral_const, Measure.restrict_apply, MeasurableSet.univ, Set.univ_inter, one_mul] at he
  rw [he, ← lintegral_indicator (Real.continuous_exp.measurable hs)]
  apply lintegral_congr
  intro t
  by_cases ht : Real.exp t ∈ s
  · simp [Set.indicator_of_mem,ht]
  · simp [Set.indicator_of_notMem,ht]

theorem exp_qmp : Measure.QuasiMeasurePreserving Real.exp volume posVol := by
  refine ⟨Real.continuous_exp.measurable,?_⟩
  have hd : (volume : Measure ℝ) ≪ volume.withDensity e :=
    withDensity_absolutelyContinuous' e_measurable.aemeasurable (ae_of_all _ e_ne_zero)
  rw [← exp_map_density]
  exact hd.map Real.continuous_exp.measurable

theorem log_map : Measure.map Real.log posVol = volume.withDensity e := by
  rw [← exp_map_density,Measure.map_map Real.measurable_log Real.continuous_exp.measurable]
  have h : Real.log ∘ Real.exp = id := funext Real.log_exp
  rw [h,Measure.map_id]

theorem log_qmp : Measure.QuasiMeasurePreserving Real.log posVol volume := by
  refine ⟨Real.measurable_log,?_⟩
  rw [log_map]
  exact withDensity_absolutelyContinuous _ _

theorem rpow_meas {μ : Measure ℝ} {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f μ) (a : ℝ) :
    AEMeasurable (fun x => (f x)^a) μ :=
  ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hf

noncomputable def T (a : ℝ) (f : ℝ → ℝ≥0∞) (u : ℝ) := e (a*u) * f (Real.exp u)
noncomputable def U (a : ℝ) (F : ℝ → ℝ≥0∞) (x : ℝ) := e (-a*Real.log x) * F (Real.log x)

theorem T_meas (a : ℝ) {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f posVol) : AEMeasurable (T a f) volume := by
  unfold T
  have hh := hf.comp_quasiMeasurePreserving exp_qmp
  exact (e_measurable.comp (measurable_const.mul measurable_id)).aemeasurable.mul hh

theorem U_meas (a : ℝ) {F : ℝ → ℝ≥0∞} (hF : AEMeasurable F volume) : AEMeasurable (U a F) posVol := by
  unfold U
  have hh := hF.comp_quasiMeasurePreserving log_qmp
  exact (e_measurable.comp (measurable_const.mul Real.measurable_log)).aemeasurable.mul hh

theorem TU (a : ℝ) (F : ℝ → ℝ≥0∞) : T a (U a F) = F := by
  ext u
  unfold T U
  rw [Real.log_exp,← mul_assoc,← e_add,show a*u + -a*u=0 by ring,e_zero,one_mul]

theorem UT_pos (a : ℝ) (f : ℝ → ℝ≥0∞) {x : ℝ} (hx : 0<x) : U a (T a f) x = f x := by
  unfold U T
  rw [Real.exp_log hx,← mul_assoc,← e_add,show -a*Real.log x+a*Real.log x=0 by ring,e_zero,one_mul]

theorem lp_transform (a p : ℝ) (hp : 0<p) (f : ℝ → ℝ≥0∞) :
    lp posVol p (fun x => powE x (a-p⁻¹)*f x) = lp volume p (T a f) := by
  unfold lp
  rw [exp_int]
  congr 1
  apply lintegral_congr
  intro t
  change e t * (powE (Real.exp t) (a-p⁻¹) * f (Real.exp t))^p = (T a f t)^p
  rw [powE_exp,ENNReal.mul_rpow_of_nonneg _ _ hp.le,e_rpow,T,
    ENNReal.mul_rpow_of_nonneg _ _ hp.le,e_rpow,← mul_assoc,← e_add]
  congr 2
  have h1 : p*p⁻¹=1 := mul_inv_cancel₀ hp.ne'
  calc
    t+p*((a-p⁻¹)*t) = p*(a*t)+t-(p*p⁻¹)*t := by ring
    _ = _ := by rw [h1]; ring

end PV
