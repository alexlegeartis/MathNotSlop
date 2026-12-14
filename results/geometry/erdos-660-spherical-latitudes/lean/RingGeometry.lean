import Overlap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace OSP.Erdos660
open scoped BigOperators

theorem squared_latitude_distance (a b R S z w : ℝ)
    (hR : R^2+z^2=1) (hS : S^2+w^2=1) :
    (R*Real.cos a-S*Real.cos b)^2 +
      (R*Real.sin a-S*Real.sin b)^2+(z-w)^2 =
       2-2*z*w-2*(R*S)*Real.cos (a-b) := by
  rw [Real.cos_sub]
  linear_combination R^2*(Real.sin_sq_add_cos_sq a)+S^2*(Real.sin_sq_add_cos_sq b)+hR+hS

theorem trace_equal_or_inverse {K : Type*} [Field K] {x y : K}
    (hx : x≠0) (hy : y≠0) (h : x+x⁻¹=y+y⁻¹) : x=y ∨ x=y⁻¹ := by
  field_simp [hx,hy] at h
  have H : (x-y)*(x*y-1)=0 := by linear_combination h
  rcases mul_eq_zero.mp H with H|H
  · exact Or.inl (sub_eq_zero.mp H)
  · exact Or.inr ((eq_div_iff hy).2 (sub_eq_zero.mp H) |>.trans (one_div y))

theorem cross_trace_card {K : Type*} [Field K] [DecidableEq K]
    (s : Finset K) (hn : ∀ x∈s,x≠0) (C A : K) (hA : A≠0) :
    s.card≤2*(s.image (fun x=>C-A*(x+x⁻¹))).card := by
  let f := fun x : K => C-A*(x+x⁻¹)
  have hc : ∀ v∈s.image f, (s.filter (fun x => f x=v)).card≤2 := by
    intro v hv
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    have Hs : s.filter (fun x => f x=f y) ⊆ {y,y⁻¹} := by
      intro x hx'
      obtain ⟨hx,H⟩ := Finset.mem_filter.mp hx'
      dsimp [f] at H
      have hmul : A*(x+x⁻¹)=A*(y+y⁻¹) := by
        exact (sub_right_inj).mp H
      have ht := mul_left_cancel₀ hA hmul
      rcases trace_equal_or_inverse (hn x hx) (hn y hy) ht with e|e
      · simp [e]
      · simp [e]
    have H := Finset.card_le_card Hs
    exact H.trans (by
      calc
        ({y,y⁻¹}:Finset K).card≤({y⁻¹}:Finset K).card+1 := Finset.card_insert_le _ _
        _=2 := by simp)
  have H : s.card = ∑ v∈s.image f,(s.filter (fun x => f x=v)).card :=
    Finset.card_eq_sum_card_image f s
  rw [H]
  calc
    _ ≤ ∑ v∈s.image f, 2 := Finset.sum_le_sum hc
    _ = _ := by simp [Nat.mul_comm,f]

theorem same_radius_mirror (R S z w : ℝ) (hz : z≠w) (hRS : R=S)
    (hR : R^2+z^2=1) (hS : S^2+w^2=1) :
    w = -z ∧ 2-2*z^2 < 2-2*z*w := by
  subst S
  have H : (z-w)*(z+w)=0 := by linear_combination hR-hS
  have H' := (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr hz)
  have hw : w = -z := by linarith
  refine ⟨hw,?_⟩
  have hz0 : z≠0 := by intro h; apply hz; rw [hw,h,neg_zero]
  rw [hw]
  nlinarith [sq_pos_of_ne_zero hz0]

#print axioms squared_latitude_distance
#print axioms cross_trace_card
#print axioms same_radius_mirror
end OSP.Erdos660
