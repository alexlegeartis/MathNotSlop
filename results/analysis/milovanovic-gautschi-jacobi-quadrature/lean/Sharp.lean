import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace JacobiSharp
theorem upper (u : ℝ) (hu : 1 < u) :
    ∃ b : ℝ, 0 < b ∧
      0 < (u+1)*(u+2)/((b+2*u+2)*(b+2*u+3)) -
        4/(b+4)*((u+1)/(b+2*u+2)) + 2/((b+3)*(b+4)) ∧
      (2/(b+4))^2 - 4/(b+4)*(2/(b+4)) + 2/((b+3)*(b+4)) < 0 := by
  have hp : 0 < u-1 := by linarith
  have h : 0 < u := by linarith
  let b := 8+8/(u-1)
  have he : 8 < b := by dsimp [b]; exact lt_add_of_pos_right _ (by positivity)
  have hb : 0 < b := by linarith
  have hid : (u-1)*b = 8*(u-1)+8 := by
    dsimp [b]; field_simp <;> ring
  have hc : 0 < (u-1)*(b^2-b-4)-4*b-8 := by
    have hmul : (u-1)*b*b = (8*(u-1)+8)*b := by rw [hid]
    linarith only [hmul, mul_pos hp (show 0 < 7*b-4 by linarith), he]
  refine ⟨b, hb, ?_, ?_⟩
  · have hh := mul_pos h hc
    field_simp
    linarith only [hh]
  · field_simp
    nlinarith

theorem lower (u : ℝ) (hu : u < 0) :
    ∃ a : ℝ, -1 < a ∧ -1 < a + u ∧ 1 - (2*a+3)/(2*a+2*u+3) < 0 := by
  refine ⟨-u, by linarith, by linarith, ?_⟩
  rw [show 2*(-u)+2*u+3=3 by ring]
  linarith

theorem middle_neg {w₁ w₂ w₃ p₁ p₂ p₃ : ℝ}
    (h₁ : p₁ = 0) (h₂ : p₂ < 0) (h₃ : p₃ = 0)
    (hex : 0 < w₁*p₁ + w₂*p₂ + w₃*p₃) : w₂ < 0 := by
  rw [h₁, h₃, mul_zero, mul_zero, zero_add, add_zero] at hex
  exact lt_of_not_ge fun hw => (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hw h₂.le)) hex
end JacobiSharp
