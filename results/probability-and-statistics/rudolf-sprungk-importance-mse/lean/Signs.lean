import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
open Finset
namespace RS
noncomputable def sgn (b : Bool) : ℝ := if b then 1 else -1
variable {n : ℕ}
def flipAt (i : Fin n) : Equiv.Perm (Fin n → Bool) where
  toFun x j := if j = i then !(x j) else x j
  invFun x j := if j = i then !(x j) else x j
  left_inv x := by funext j; by_cases h : j=i <;> simp [h]
  right_inv x := by funext j; by_cases h : j=i <;> simp [h]
lemma corr (i j : Fin n) :
    (∑ x : Fin n → Bool, sgn (x i)*sgn (x j)) = if j=i then (2:ℝ)^n else 0 := by
  by_cases h : j=i
  · subst j
    have H (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]
    simp [H, Fintype.card_fun]
  rw [if_neg h]
  have H (x : Fin n → Bool) : sgn (flipAt i x i)*sgn (flipAt i x j) =
      -(sgn (x i)*sgn (x j)) := by
    cases hi : x i <;> cases hj : x j <;> simp [flipAt, h, hi, hj, sgn]
  have he := Equiv.sum_comp (flipAt i) (fun x => sgn (x i)*sgn (x j))
  simp only [H, sum_neg_distrib] at he
  linarith
lemma sign_square (n : ℕ) :
    (∑ x : Fin n → Bool, (∑ i, sgn (x i))^2) = (n:ℝ)*2^n := by
  have row (i : Fin n) : (∑ x : Fin n → Bool, ∑ j, sgn (x i)*sgn (x j)) = (2:ℝ)^n := by
    rw [sum_comm]
    simp [corr]
  calc
    _ = ∑ x : Fin n→Bool,∑ i, ∑ j,sgn (x i)*sgn (x j) := by
      apply sum_congr rfl
      intro x _
      simp [sq,sum_mul,mul_sum] <;> rw [sum_comm]
    _ = ∑ i : Fin n,∑ x : Fin n→Bool,∑ j,sgn (x i)*sgn (x j) := sum_comm
    _ = _ := by simp [row,nsmul_eq_mul]
end RS
