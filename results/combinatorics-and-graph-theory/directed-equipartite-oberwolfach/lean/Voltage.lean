import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace VoltageLift
abbrev K := ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
lemma scale (u v w : K) (h : u+v+w ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ u+v+w+3*a=0 := by
  refine ⟨-(u+v+w)*2, mul_ne_zero (neg_ne_zero.mpr h) (by decide), ?_⟩
  have H : (3:K)*2=1 := by decide
  linear_combination -(u+v+w)*H
lemma edge {a b b' d e : K} (ha : a ≠ 0) (h : b'-b = d-a*e) (x y : K) :
    (a*y+b')-(a*x+b) = d ↔ y-x=e := by
  have E : (a*y+b')-(a*x+b)-d = a*(y-x-e) := by linear_combination h
  rw [← sub_eq_zero, E, mul_eq_zero, or_iff_right ha, sub_eq_zero]
lemma vertex {a : K} (ha : a ≠ 0) (b : K) :
    Function.Bijective (fun x : K => a*x+b) := by
  apply (Finite.injective_iff_bijective).mp
  intro x y he
  exact mul_left_cancel₀ ha (add_right_cancel he)
lemma triangle (u v w : K) (h : u+v+w ≠ 0) :
    ∃ a b c : K, a ≠ 0 ∧ b-0=u-a*(-1) ∧ c-b=v-a*(-1) ∧ 0-c=w-a*(-1) := by
  obtain ⟨a,ha,hs⟩ := scale u v w h
  refine ⟨a,u+a,u+a+v+a,ha,by ring,by ring,?_⟩
  linear_combination -hs
lemma pentagon (u v w s t : K) (h : u+v+w+s+t=0) :
    ∃ b c d e : K, b-0=u ∧ c-b=v ∧ d-c=w ∧ e-d=s ∧ 0-e=t := by
  refine ⟨u,u+v,u+v+w,u+v+w+s,by ring,by ring,by ring,by ring,?_⟩
  linear_combination -h
end VoltageLift
