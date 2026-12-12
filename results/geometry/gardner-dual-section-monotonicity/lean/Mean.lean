import Taylor
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace GardnerSection
open MeasureTheory

theorem average_expansion {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {a b f : Ω → ℝ} {M t : ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hf : Integrable f μ)
    (err : ∀ᵐ w ∂μ, |f w - 1 - t*a w - t^2*b w| ≤ M* |t|^3) :
    |(∫ w, f w ∂μ) - 1 - t*(∫ w, a w ∂μ) - t^2*(∫ w, b w ∂μ)| ≤ M* |t|^3 := by
  let R : Ω → ℝ := fun w => f w - 1 - t*a w - t^2*b w
  have ir : Integrable R μ :=
    ((hf.sub (integrable_const 1)).sub (ha.const_mul t)).sub (hb.const_mul (t^2))
  have hr : (∫ w, R w ∂μ) = (∫ w, f w ∂μ) - 1 - t*(∫ w, a w ∂μ) -
      t^2*(∫ w, b w ∂μ) := by
    calc
      _ = (∫ w, f w - 1 - t*a w ∂μ) - ∫ w, t^2*b w ∂μ :=
        integral_sub ((hf.sub (integrable_const 1)).sub (ha.const_mul t)) (hb.const_mul (t^2))
      _ = ((∫ w, f w - 1 ∂μ) - ∫ w, t*a w ∂μ) - ∫ w, t^2*b w ∂μ := by
        congr 1
        exact integral_sub (hf.sub (integrable_const 1)) (ha.const_mul t)
      _ = _ := by
        have h : (∫ w, f w - 1 ∂μ) = (∫ w, f w ∂μ) - ∫ _ : Ω, (1:ℝ) ∂μ :=
          integral_sub hf (integrable_const 1)
        rw [h, integral_const_mul, integral_const_mul]
        simp
  rw [← hr]
  calc
    _ ≤ ∫ w, |R w| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : Ω, M* |t|^3 ∂μ := integral_mono_ae ir.abs (integrable_const _) err
    _ = _ := by simp

theorem coefficient_in_average {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {a b a2 f : Ω → ℝ} {M t r U0 W0 : ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (ha2 : Integrable a2 μ)
    (hf : Integrable f μ)
    (meanA : ∫ w, a w ∂μ = 0)
    (meanB : ∫ w, b w ∂μ = U0)
    (meanA2 : ∫ w, a2 w ∂μ = W0)
    (err : ∀ᵐ w ∂μ, |f w - 1 - t*(r*a w) -
      t^2*(r*b w+(r*(r-1)/2)*a2 w)| ≤ M * |t|^3) :
    |(∫ w, f w ∂μ) - 1 - (r*U0+(r*(r-1)/2)*W0)*t^2| ≤ M * |t|^3 := by
  have g : Integrable (fun w => r*b w+(r*(r-1)/2)*a2 w) μ :=
    (hb.const_mul r).add (ha2.const_mul _)
  have he := average_expansion μ (ha.const_mul r) g hf err
  rw [integral_const_mul,meanA,integral_add (hb.const_mul r) (ha2.const_mul _),
    integral_const_mul,integral_const_mul,meanB,meanA2,mul_zero,mul_zero,sub_zero] at he
  rwa [mul_comm (t^2) _] at he

#print axioms coefficient_in_average
end GardnerSection
