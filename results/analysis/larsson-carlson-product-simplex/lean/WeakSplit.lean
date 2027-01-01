import Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open Real Set MeasureTheory
namespace WeakSplit
theorem split {A B d d₀ d₁ q θ : ℝ} (ha : 0 < A) (hb : 0 < B) (hd : 0 < d)
    (hδ : d₁ < d₀) (hθ : 0 < θ) (ht : θ < 1)
    (eq : d = θ*d₀+(1-θ)*d₁+q) :
    let T := (A/B)^(1/(d₀-d₁))
    B^(1/d)*(∫ t : ℝ in Ioc 0 T, t^(-(q+d₁)/d)) +
    A^(1/d)*(∫ t : ℝ in Ioi T, t^(-(q+d₀)/d)) =
      (d/(θ*(d₀-d₁)) + d/((1-θ)*(d₀-d₁))) * (A^(θ/d)*B^((1-θ)/d)) := by
  intro T
  have hp : 0 < T := by unfold T; positivity
  have hD := sub_pos.mpr hδ
  have hs := sub_pos.mpr ht
  have e₁ : -(q+d₁)/d+1 = θ*(d₀-d₁)/d := by
    field_simp
    linarith
  have e₀ : -(q+d₀)/d+1 = -((1-θ)*(d₀-d₁)/d) := by
    field_simp
    linarith
  have h₁ : -1 < -(q+d₁)/d := by linarith [div_pos (mul_pos hθ hD) hd]
  have h₀ : -(q+d₀)/d < -1 := by linarith [div_pos (mul_pos hs hD) hd]
  have sc (x : ℝ) :
      T^(x*(d₀-d₁)/d) = A^(x/d)/B^(x/d) := by
    unfold T
    rw [← Real.rpow_mul (div_pos ha hb).le, show 1/(d₀-d₁)*(x*(d₀-d₁)/d) = x/d by
      field_simp, Real.div_rpow ha.le hb.le]
  have b : B^(1/d)*T^(θ*(d₀-d₁)/d) = A^(θ/d)*B^((1-θ)/d) := by
    rw [sc, sub_div, Real.rpow_sub hb]
    ring
  have a : A^(1/d)*T^(-((1-θ)*(d₀-d₁)/d)) = A^(θ/d)*B^((1-θ)/d) := by
    rw [Real.rpow_neg hp.le, sc, ← div_eq_mul_inv, div_div_eq_mul_div,
      mul_div_right_comm, ← Real.rpow_sub ha, show 1/d-(1-θ)/d = θ/d by ring]
  rw [← intervalIntegral.integral_of_le hp.le, integral_rpow (Or.inl h₁),
    integral_Ioi_rpow_of_lt h₀ hp, Real.zero_rpow (by linarith : -(q+d₁)/d+1 ≠ 0),
    sub_zero, e₁, e₀, ← mul_div_assoc, ← mul_div_assoc, mul_neg, a, b]
  field_simp <;> ring
end WeakSplit
