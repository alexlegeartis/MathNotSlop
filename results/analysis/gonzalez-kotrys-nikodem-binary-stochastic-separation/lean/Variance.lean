import Quadratic
import Mathlib.Tactic.LinearCombination
open Finset MeasureTheory
namespace StochSep
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
noncomputable def euclQ (x : Fin d → ℝ) := ∑ i, x i ^ 2
theorem eucl_gap (x y : Fin d → ℝ) (a b : ℝ) (h : a+b=1) :
    a * euclQ x + b * euclQ y - euclQ (a • x + b • y) =
      a*b*euclQ (x-y) := by
  unfold euclQ
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  linear_combination -(a*x i^2 + b*y i^2) * h

theorem eucl_iff (μ : Measure Ω) (D : Set (Fin d → ℝ)) (C : Ω → ℝ)
    (Z : (Fin d → ℝ) → Ω → ℝ) :
    StrongQ μ D euclQ C Z ↔
      ∀ x ∈ D, ∀ y ∈ D, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
        ∀ᵐ w ∂μ, Z (a • x + b • y) w ≤ a*Z x w + b*Z y w - C w*(a*b*euclQ (x-y)) := by
  constructor <;> intro H x hx y hy a b ha hb h
  · rw [← eucl_gap x y a b h]
    exact H x hx y hy a b ha hb h
  · rw [eucl_gap x y a b h]
    exact H x hx y hy a b ha hb h
end StochSep
