import Fourier
import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open MeasureTheory
namespace Codiff
noncomputable section
variable [MeasurableSpace Circle] [BorelSpace Circle]
def momentZ (μ : Measure Circle) (n : ℤ) := ∫ z : Circle, (z : ℂ)^n ∂μ
theorem orth (μ : Measure Circle) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    (n : ℤ) : momentZ μ n = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · simp [momentZ, hn]
  rw [if_neg hn]
  have nr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  let a := Circle.exp (Real.pi / n)
  have ha : (a : ℂ)^n = -1 := by
    unfold a
    rw [← Circle.coe_zpow, ← Circle.exp_intCast_mul, show (n : ℝ) * (Real.pi / n) = Real.pi by field_simp,
        Circle.coe_exp, Complex.exp_pi_mul_I]
  have he := integral_mul_left_eq_self (μ := μ) (fun z : Circle => (z : ℂ)^n) a
  simp only [Circle.coe_mul, mul_zpow, ha, neg_one_mul, integral_neg] at he
  unfold momentZ
  linear_combination -he / 2

def spectral (μ : Measure Circle) (p : Circle → ℝ) :=
  μ.withDensity fun z => ENNReal.ofReal (p z)
theorem density_moment (μ : Measure Circle) (p : Circle → ℝ) (hp : Measurable p)
    (hn : ∀ z, 0 ≤ p z) (n : ℤ) :
    momentZ (spectral μ p) n = ∫ z : Circle, (p z : ℂ) * (z : ℂ)^n ∂μ := by
  unfold momentZ spectral
  rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [hn, Complex.real_smul]
end
end Codiff
