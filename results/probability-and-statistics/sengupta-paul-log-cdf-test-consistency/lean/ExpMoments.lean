import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
namespace SP
noncomputable section
lemma exp_expectation : ∫ x : ℝ, x ∂expMeasure 1 = 1 := by
  change ∫ x : ℝ, x ∂(volume.withDensity (exponentialPDF 1)) = 1
  have hm : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun x => ENNReal.ofReal_lt_top) (fun x : ℝ => x)]
  have he : (fun x : ℝ => (exponentialPDF 1 x).toReal • x) =
      (Ioi (0:ℝ)).indicator (fun x => x * exp (-x)) := by
    funext x
    by_cases h : 0 < x
    · rw [Set.indicator_of_mem (show x ∈ Ioi (0:ℝ) from h), exponentialPDF_of_nonneg h.le]
      simp [ENNReal.toReal_ofReal (Real.exp_pos (-x)).le, smul_eq_mul, mul_comm]
    · have h' : x ≤ 0 := le_of_not_gt h
      by_cases hh : x = 0
      · simp [hh]
      · rw [Set.indicator_of_notMem (show x ∉ Ioi (0:ℝ) from h), exponentialPDF_of_neg (lt_of_le_of_ne h' hh)]
        simp [smul_eq_mul]
  rw [he, integral_indicator measurableSet_Ioi]
  have H := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1) (by norm_num) (by norm_num)
  norm_num [show (2:ℝ)-1=1 by norm_num, Real.rpow_one, show Real.Gamma 2 = 1 by rw [show (2:ℝ) = 1+1 by norm_num, Real.Gamma_add_one one_ne_zero]; simp] at H
  exact H
lemma exp_integrable : Integrable (fun x : ℝ => x) (expMeasure 1) := by
  by_contra h
  have H := integral_undef h
  rw [exp_expectation] at H
  norm_num at H
end
end SP
