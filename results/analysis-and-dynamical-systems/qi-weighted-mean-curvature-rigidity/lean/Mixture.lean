import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory
namespace QiScalar
lemma mixture_skew {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (R : Ω → ℝ)
    (h : ∀ᵐ x ∂μ, 0 ≤ R x) (h1 : Integrable R μ)
    (h2 : Integrable (fun x => R x^2) μ) (h3 : Integrable (fun x => R x^3) μ)
    {r1 r2 r3 : ℝ} (e1 : (∫ x,R x ∂μ) = 2*r1)
    (e2 : (∫ x,R x^2 ∂μ) = 3*r2) (e3 : (∫ x,R x^3 ∂μ) = 4*r3) :
    0 ≤ r3-3*r1*r2+2*r1^3 := by
  have hn : 0 ≤ ∫ x, (R x^3 - (4*r1)*R x^2) + (4*r1^2)*R x ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [h] with x hx
    have e : R x^3 - (4*r1)*R x^2 + (4*r1^2)*R x = R x*(R x-2*r1)^2 := by ring
    rw [e]; exact mul_nonneg hx (sq_nonneg _)
  erw [integral_add (h3.sub (h2.const_mul _)) (h1.const_mul _),
      integral_sub h3 (h2.const_mul _), integral_const_mul, integral_const_mul,e1,e2,e3] at hn
  linarith
end QiScalar
