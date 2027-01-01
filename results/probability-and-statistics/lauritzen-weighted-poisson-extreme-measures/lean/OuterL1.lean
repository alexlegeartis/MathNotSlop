import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Set
theorem outerL1 (f : ℝ → ℂ) (a b e : ℝ) (hab : a ≤ b) (hb : 0 ≤ b)
    (he : 0 ≤ e) (hf : Continuous f)
    (ht : ∀ x, a < |x| → |x| ≤ b → ‖f x‖ ≤ e) :
    (∫ x : ℝ, ‖(Icc (-b) b).indicator f x - (Icc (-a) a).indicator f x‖) ≤ 2*b*e := by
  have intF (r : ℝ) : Integrable ((Icc (-r) r).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (hf.integrableOn_Icc)
  have intE : Integrable ((Icc (-b) b).indicator (fun _ => e)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (continuous_const.integrableOn_Icc)
  have h := integral_mono ((intF b).sub (intF a)).norm intE (by
    intro x
    change ‖(Icc (-b) b).indicator f x-(Icc (-a) a).indicator f x‖≤(Icc (-b) b).indicator (fun _=>e) x
    by_cases h : x ∈ Icc (-b) b
    · rw [indicator_of_mem h, indicator_of_mem h]
      by_cases ha : x ∈ Icc (-a) a
      · rw [indicator_of_mem ha,sub_self,norm_zero]; exact he
      · rw [indicator_of_notMem ha,sub_zero]
        exact ht x (lt_of_not_ge (fun hx => ha (abs_le.mp hx))) (abs_le.mpr h)
    · have ha : x ∉ Icc (-a) a := fun hx => h (abs_le.mp ((abs_le.mpr hx).trans hab))
      rw [indicator_of_notMem h,indicator_of_notMem h,indicator_of_notMem ha]; simp)
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ b - -b), smul_eq_mul] at h
  convert h using 1
  <;> first | rfl | ring
