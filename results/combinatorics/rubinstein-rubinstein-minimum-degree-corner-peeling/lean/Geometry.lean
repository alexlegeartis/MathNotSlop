import Example
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Linarith
namespace CornerPeeling
open Set
abbrev Point := Coord → ℝ

def K : Set Point :=
  {x | x a + x b < 0 ∧ (∀ i∈P, x i < x a) ∧ (∀ i∈Q, x i < x b)}

lemma strict_weighted {r s u v x y:ℝ} (hr:0≤r) (hs:0≤s) (hrs:r+s=1)
    (hu:u<v) (hx:x<y) : r*u+s*x<r*v+s*y := by
  by_cases hp:0<r
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu hp) (mul_le_mul_of_nonneg_left hx.le hs)
  · have hs' : 0<s := by linarith
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hu.le hr) (mul_lt_mul_of_pos_left hx hs')

theorem K_convex : Convex ℝ K := by
  intro x hx y hy r s hr hs hrs
  rcases hx with ⟨hx0,hxp,hxq⟩
  rcases hy with ⟨hy0,hyp,hyq⟩
  change r*x a+s*y a+(r*x b+s*y b)<0 ∧
    (∀ i∈P,r*x i+s*y i<r*x a+s*y a) ∧
    (∀ i∈Q,r*x i+s*y i<r*x b+s*y b)
  refine ⟨?_,fun i hi=>strict_weighted hr hs hrs (hxp i hi) (hyp i hi),
    fun i hi=>strict_weighted hr hs hrs (hxq i hi) (hyq i hi)⟩
  have H := strict_weighted hr hs hrs hx0 hy0
  simp only [mul_add,mul_zero,add_zero] at H
  linarith

theorem K_open : IsOpen K := by
  have ca (i:Coord) : Continuous (fun x:Point=>x i) := continuous_apply i
  have H₀ : IsOpen {x:Point|x a+x b<0} :=
    isOpen_lt ((ca a).add (ca b)) continuous_const
  have H₁ : IsOpen {x:Point|∀ i∈P, x i<x a} := by
    rw [show {x:Point|∀ i∈P, x i<x a} = ⋂ i∈P, {x:Point|x i<x a} by ext x;simp]
    exact isOpen_biInter_finset (fun i _=>isOpen_lt (ca i) (ca a))
  have H₂ : IsOpen {x:Point|∀ i∈Q, x i<x b} := by
    rw [show {x:Point|∀ i∈Q, x i<x b} = ⋂ i∈Q, {x:Point|x i<x b} by ext x;simp]
    exact isOpen_biInter_finset (fun i _=>isOpen_lt (ca i) (ca b))
  exact H₀.inter (H₁.inter H₂)
end CornerPeeling
