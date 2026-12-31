import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Polynomial Finset
open scoped BigOperators
namespace BN

noncomputable def T : Nat → Polynomial ℝ
| 0 => 1
| 1 => X
| n+2 => C 2 * X * T (n+1) - T n

noncomputable def U : Nat → Polynomial ℝ
| 0 => 1
| 1 => C 2 * X
| n+2 => C 2 * X * U (n+1) - U n

theorem T_natDegree_le (n : Nat) : (T n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T]
  | one => simp [T]
  | more n h₀ h₁ =>
    rw [T]
    calc
      _ ≤ max (C 2 * X * T (n+1)).natDegree (T n).natDegree :=
        Polynomial.natDegree_sub_le _ _
      _ ≤ n+2 := by
        apply max_le
        · calc
            _ ≤ (C (2:ℝ) * X).natDegree + (T (n+1)).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ n+2 := by
                have h : (C (2:ℝ) * X).natDegree ≤ 1 :=
                  Polynomial.natDegree_C_mul_le _ _ |>.trans Polynomial.natDegree_X_le
                omega
        · omega

def absIndex (n j : Nat) : Nat := if j+1≤n then n-(j+1) else j+1-n

theorem absIndex_le (n j : Nat) (hj : j<2*n) : absIndex n j≤n := by
  unfold absIndex
  split <;> omega

def err (n : Nat) (a : ℝ) : ℝ := (1+a)*a^(2*n)

noncomputable def P (n : Nat) (a : ℝ) : Polynomial ℝ :=
    C (1/(1+err n a)) *
      (C a * T n + C (1-a^2) *
        ∑ j ∈ Finset.range (2*n), C ((-a)^j) * T (absIndex n j))

theorem P_eval (n : Nat) (a x : ℝ) :
    (P n a).eval x =
      (a*(T n).eval x + (1-a^2)*
        ∑ j ∈ Finset.range (2*n), (-a)^j*(T (absIndex n j)).eval x)/(1+err n a) := by
  simp only [P,eval_mul,eval_C,eval_add,eval_finsetSum]
  ring

theorem P_natDegree_le (n : Nat) (a : ℝ) : (P n a).natDegree ≤ n := by
  unfold P
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (T_natDegree_le n)
  · apply (Polynomial.natDegree_C_mul_le _ _).trans
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((T_natDegree_le _).trans (absIndex_le n j (Finset.mem_range.mp hj)))

theorem T11_eq :
    T 11 = C 1024*X^11 - C 2816*X^9 + C 2816*X^7 - C 1232*X^5 + C 220*X^3 - C 11*X := by
  simp only [T,C_ofNat]
  ring

theorem T11_deriv_eval (x : ℝ) :
    (T 11).derivative.eval x =
      11264*x^10-25344*x^8+19712*x^6-6160*x^4+660*x^2-11 := by
  rw [T11_eq]
  simp [Polynomial.derivative_sub,Polynomial.derivative_add,Polynomial.derivative_mul,
    Polynomial.derivative_pow,Polynomial.derivative_C,Polynomial.derivative_X]
  ring

#print axioms P_natDegree_le
#print axioms T11_deriv_eval
end BN
