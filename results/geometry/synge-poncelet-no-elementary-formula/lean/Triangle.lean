import Base
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
namespace Synge

theorem halfspaces {s c x y : ℝ} (hs : 0 < s) (hc : 0 < c) (hu : s^2+c^2=1) :
    (2*s^2-1 ≤ x ∧ s*x+c*y ≤ s ∧ s*x-c*y ≤ s) ↔
    ∃ a b d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ d ∧ a+b+d=1 ∧
      x=a+(b+d)*(2*s^2-1) ∧ y=(b-d)*(2*s*c) := by
  constructor
  · rintro ⟨hl,ht,hb⟩
    refine ⟨(x-(2*s^2-1))/(2*c^2),(s-(s*x-c*y))/(4*s*c^2),
      (s-(s*x+c*y))/(4*s*c^2), div_nonneg (sub_nonneg.mpr hl) (by positivity),
      div_nonneg (sub_nonneg.mpr hb) (by positivity),
      div_nonneg (sub_nonneg.mpr ht) (by positivity),?_,?_,?_⟩
    · have hL : 2*s^2-1 = 1-2*c^2 := by linarith
      rw [hL]; field_simp <;> ring
    · have hL : 2*s^2-1 = 1-2*c^2 := by linarith
      rw [hL]; field_simp <;> ring
    · field_simp <;> ring
  · rintro ⟨a,b,d,ha,hb,hd,hsum,rfl,rfl⟩
    have e : a=1-b-d := by linarith
    rw [e]
    have hL : 2*s^2-1 = 1-2*c^2 := by linarith
    rw [hL]
    refine ⟨?_,?_,?_⟩
    · rw [e] at ha
      linarith [mul_nonneg ha (sq_nonneg c)]
    · linarith [mul_nonneg hd (mul_nonneg hs.le (sq_nonneg c))]
    · linarith [mul_nonneg hb (mul_nonneg hs.le (sq_nonneg c))]

theorem next_angle (u : ℝ) :
    2 * Real.sin ((Real.pi/2-u)/2) * Real.cos ((Real.pi/2-u)/2)^3 =
    Real.cos u * (1+Real.sin u)/2 := by
  let v := (Real.pi/2-u)/2
  have he : 2*v=Real.pi/2-u := by unfold v; ring
  have h₁ : Real.cos u = 2*Real.sin v*Real.cos v := by
    rw [← Real.sin_two_mul,he,Real.sin_pi_div_two_sub]
  have h₂ : Real.sin u = 2*Real.cos v^2-1 := by
    rw [← Real.cos_two_mul,he,Real.cos_pi_div_two_sub]
  rw [h₁,h₂]
  unfold v
  ring

theorem radius_step (u : ℝ) : 2*Real.sin u*Real.cos u^3 =
    2 * (2*Real.sin u*(1-Real.sin u)) *
      (2*Real.sin ((Real.pi/2-u)/2)*Real.cos ((Real.pi/2-u)/2)^3) := by
  rw [next_angle]
  linear_combination 2*Real.sin u*Real.cos u*(Real.sin_sq_add_cos_sq u)
end Synge
