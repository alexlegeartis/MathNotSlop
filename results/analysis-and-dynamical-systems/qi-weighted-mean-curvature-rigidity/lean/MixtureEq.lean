import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory
namespace QiScalar
lemma mixture_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (R : Ω → ℝ)
    (h : ∀ᵐ x ∂μ, 0 ≤ R x) (h1 : Integrable R μ)
    (h2 : Integrable (fun x => R x^2) μ) (h3 : Integrable (fun x => R x^3) μ)
    {r1 r2 r3 : ℝ} (e1 : (∫ x,R x ∂μ) = 2*r1)
    (e2 : (∫ x,R x^2 ∂μ) = 3*r2) (e3 : (∫ x,R x^3 ∂μ) = 4*r3) (hm : 0 ≤ r1) (he : r3-3*r1*r2+2*r1^3=0) :
    ∀ᵐ x ∂μ, R x = 2*r1 := by
  let f := fun x => (R x^3 - (4*r1)*R x^2) + (4*r1^2)*R x
  have hf : Integrable f μ := (h3.sub (h2.const_mul _)).add (h1.const_mul _)
  have fac (x : Ω) : f x = R x*(R x-2*r1)^2 := by unfold f; ring
  have hz : (∫ x, f x ∂μ) = 0 := by
    unfold f
    erw [integral_add (h3.sub (h2.const_mul _)) (h1.const_mul _),
      integral_sub h3 (h2.const_mul _), integral_const_mul, integral_const_mul,e1,e2,e3]
    linarith
  have nn : 0 ≤ᵐ[μ] f := by
    filter_upwards [h] with x hx
    change 0 ≤ f x; rw [fac]; exact mul_nonneg hx (sq_nonneg _)
  have zz := (integral_eq_zero_iff_of_nonneg_ae nn hf).mp hz
  have hl : 0 ≤ᵐ[μ] (fun x => 2*r1-R x) := by
    filter_upwards [zz] with x hx
    change f x = 0 at hx
    rw [fac] at hx
    change 0 ≤ 2*r1-R x
    rcases mul_eq_zero.mp hx with h0|h0
    · linarith
    · nlinarith
  have hi : Integrable (fun x => 2*r1-R x) μ := (integrable_const _).sub h1
  have hu : (∫ x, 2*r1-R x ∂μ) = 0 := by
    rw [integral_sub (integrable_const _) h1,e1]; simp
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hl hi).mp hu] with x hx
  exact (sub_eq_zero.mp (show 2*r1-R x=0 from hx)).symm
end QiScalar
