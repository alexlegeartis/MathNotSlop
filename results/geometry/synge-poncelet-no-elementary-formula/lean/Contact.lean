import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace Synge

def TangentData (s c x y r : ℝ) : Prop :=
  r > 0 ∧ x - (2*s^2-1) = r ∧ s - (s*x+c*y) = r ∧ s - (s*x-c*y) = r

theorem incircle_unique {s c x y r : ℝ} (hs : 0 < s) (h : s < 1) (hc : 0 < c) :
    TangentData s c x y r ↔ x=2*s-1 ∧ y=0 ∧ r=2*s*(1-s) := by
  constructor
  · rintro ⟨_,hb,hp,hm⟩
    have hy : y = 0 := by
      apply mul_left_cancel₀ hc.ne'
      linarith
    have hx : x = 2*s-1 := by
      apply mul_left_cancel₀ (show s+1 ≠ 0 by linarith)
      linarith
    exact ⟨hx,hy,by rw [hx] at hb; linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨mul_pos (by linarith) (by linarith),by ring,by ring,by ring⟩

-- Use c and -c for the two sides. The foot lies at fraction 1-s from the apex.
theorem contact_scalar {s c u r : ℝ} (h : s^2+c^2=1)
    (hu : u=2*s-1) (hr : r=2*s*(1-s)) :
    u-r=2*s^2-1 ∧
    s*(2*s^2-1)+c*(2*s*c)=s ∧
    s*(u+r*s)+c*(r*c)=s ∧
    (u+r*s-u)^2+(r*c)^2=r^2 ∧
    u+r*s=s+(1-s)*(2*s^2-1) ∧ r*c=(1-s)*(2*s*c) := by
  subst u
  subst r
  refine ⟨by ring,?_,?_,?_,by ring,by ring⟩
  · linear_combination 2*s*h
  · linear_combination 2*s*(1-s)*h
  · linear_combination (2*s*(1-s))^2*h

-- Disk inclusion by the two-dimensional Cauchy identity.
theorem side_bound {s c u r x y : ℝ} (h : s^2+c^2=1)
    (hr : 0 < r) (hu : s-s*u=r) (hd : (x-u)^2+y^2 ≤ r^2) :
    s*x+c*y ≤ s := by
  have he : (s*(x-u)+c*y)^2+(c*(x-u)-s*y)^2 = (x-u)^2+y^2 := by
    linear_combination ((x-u)^2+y^2)*h
  have hh : (s*(x-u)+c*y)^2 ≤ r^2 := by linarith [sq_nonneg (c*(x-u)-s*y)]
  have ht : s*(x-u)+c*y ≤ r := by nlinarith
  linarith
end Synge
