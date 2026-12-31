import ActualFaces
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace WinterW

lemma strip_fibre (a b c d t:ℝ):
    (Prod.mk t ⁻¹' strip a b c d)=if t∈Icc a b then Icc (-(c+d*t)) (c+d*t) else ∅:=by
  classical
  by_cases ht:t∈Icc a b
  · rw [if_pos ht]
    ext s
    change (t∈Icc a b ∧ |s|≤c+d*t)↔s∈Icc (-(c+d*t)) (c+d*t)
    rw [abs_le]
    simp [ht]
  · rw [if_neg ht]
    ext s
    change (t∈Icc a b∧|s|≤c+d*t)↔s∈(∅:Set ℝ)
    simp [ht]

/-- Standard affine strip area from kernel-verified product measure
Fubini and the integral of a linear function. -/
theorem stripLaw_proved:StripAreaLaw:=by
  intro a b c d hab hw
  classical
  let f:ℝ→ℝ:=fun t=>2*(c+d*t)
  have fcont:Continuous f:=continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id))
  have fint:IntegrableOn f (Icc a b):=fcont.continuousOn.integrableOn_Icc
  have fnon:0≤ᵐ[(volume:Measure ℝ).restrict (Icc a b)] f:=
    (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ (fun t ht=>mul_nonneg (by norm_num) (hw t ht)))
  have fibre:∀ t:ℝ,(volume:Measure ℝ) (Prod.mk t ⁻¹' strip a b c d)=
      (Icc a b).indicator (fun z=>ENNReal.ofReal (f z)) t:=by
    intro t
    rw [strip_fibre]
    by_cases ht:t∈Icc a b
    · rw [if_pos ht,indicator_of_mem ht,Real.volume_Icc]
      congr 1
      unfold f
      ring
    · rw [if_neg ht,indicator_of_notMem ht,measure_empty]
  unfold vol2
  change (((volume:Measure ℝ).prod volume) (strip a b c d)).toReal=_
  rw [Measure.prod_apply (strip_closed a b c d).measurableSet]
  simp_rw [fibre]
  rw [lintegral_indicator measurableSet_Icc,←ofReal_integral_eq_lintegral_ofReal fint fnon,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae fnon)]
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hab]
  unfold f
  have hconst:IntervalIntegrable (fun _ : ℝ=>c) volume a b:=continuous_const.intervalIntegrable _ _
  have hlin:IntervalIntegrable (fun x:ℝ=>d*x) volume a b:=(continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hconst hlin,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id]
  simp [smul_eq_mul]
  ring

#print axioms stripLaw_proved
end WinterW
