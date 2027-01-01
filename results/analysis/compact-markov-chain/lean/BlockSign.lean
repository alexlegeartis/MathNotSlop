import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
namespace BlockSign
abbrev Bits (n : ℕ) := Fin n → ZMod 2
abbrev T := ZMod 2 × ZMod 2 × ZMod 2
def split : Bits 6 ≃ T × T where
  toFun v := ((v 0,v 1,v 2),(v 3,v 4,v 5))
  invFun p := ![p.1.1,p.1.2.1,p.1.2.2,p.2.1,p.2.2.1,p.2.2.2]
  left_inv v := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
def bits (i : Fin 8) : T :=
  (↑(i.val%2), ↑(i.val/2%2), ↑(i.val/4))
def dot (x y : T) : ZMod 2 := x.1*y.1+x.2.1*y.2.1+x.2.2*y.2.2
-- multiplication in the basis 1,t,t² modulo t³+t+1
def act (c : Fin 8) (v : T) : T :=
  let (a,b,d) := bits c
  let (x,y,z) := v
  (a*x+b*z+d*y, a*y+b*x+b*z+d*y+d*z, a*z+b*y+d*x+d*z)
def quad (c : Fin 8) (v : Bits 6) := dot (act c (split v).1) (split v).2
set_option maxHeartbeats 6000000 in
theorem sep : ∀ c d : Fin 8, c ≠ d → ∀ u v : T,
    act c u + act d u = act c v + act d v → u = v := by decide +kernel
def sg (b : ZMod 2) : ℤ := (-1:ℤ)^b.val
set_option maxHeartbeats 2000000 in
theorem orth : ∀ x : T, (∑ y : T, sg (dot x y)) = if x=0 then 8 else 0 := by
  decide +kernel
lemma sg_add : ∀ a b, sg (a+b) = sg a * sg b := by decide +kernel
lemma dot_add (x y z : T) : dot (x+y) z = dot x z + dot y z := by
  simp [dot];ring
lemma parts (a v : Bits 6) : (∑ j, a j*v j) =
    dot (split a).1 (split v).1 + dot (split a).2 (split v).2 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,dot]
  change a 0*v 0+(a 1*v 1+(a 2*v 2+(a 3*v 3+(a 4*v 4+a 5*v 5)))) =
    (a 0*v 0+a 1*v 1+a 2*v 2)+(a 3*v 3+a 4*v 4+a 5*v 5)
  ring
theorem block (c d : Fin 8) (h : c ≠ d) (a : Bits 6) :
    |∑ v : Bits 6, (-1:ℝ)^(quad c v + quad d v + ∑ j,a j*v j).val| ≤ 8 := by
  let f (x : T) := act c x + act d x + (split a).2
  have hi : Function.Injective f := by
    intro x y he
    exact sep c d h x y (add_right_cancel he)
  obtain ⟨x₀,h₀⟩ := (Finite.injective_iff_surjective.mp hi) 0
  have row (x : T) : (∑ y : T, sg (quad c (split.symm (x,y)) + quad d (split.symm (x,y)) +
      ∑ j,a j*split.symm (x,y) j)) =
      sg (dot (split a).1 x) * (if x=x₀ then 8 else 0) := by
    have e : f x = 0 ↔ x = x₀ := by rw [← h₀, hi.eq_iff]
    simp only [← e]
    rw [← orth,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [← sg_add,parts]
    simp only [quad,Equiv.apply_symm_apply,f,dot_add]
    congr 1
    ring
  have H : (∑ v : Bits 6, sg (quad c v + quad d v + ∑ j,a j*v j)) =
      sg (dot (split a).1 x₀) * 8 := by
    rw [← Equiv.sum_comp split.symm, Fintype.sum_prod_type]
    simp_rw [row]
    simp
  have hcast := congrArg (fun z : ℤ => (z:ℝ)) H
  simp only [sg, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,Int.cast_one,
    Int.cast_ofNat] at hcast
  rw [hcast,abs_mul,abs_pow]
  norm_num
end BlockSign
