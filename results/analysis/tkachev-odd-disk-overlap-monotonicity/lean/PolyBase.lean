import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic
open Polynomial Finset BigOperators
namespace Tk
noncomputable section
/-- Coefficients of P_k^(1,b)(1−2y)/P_k^(1,b)(1), for natural b. -/
def coeffQ (k b : ℕ) : ℕ→ℚ
  | 0 => 1
  | r+1 => -(coeffQ k b r)*((k:ℚ)-r)*((k:ℚ)+b+2+r)/((r+1:ℚ)*(r+2))
def coeffR (k b r : ℕ) : ℝ := (coeffQ k b r : ℝ)
def poly (k b : ℕ) : Polynomial ℝ := ∑ r∈range (k+1),C (coeffR k b r)*X^r
def F (k b : ℕ) (y : ℝ) : ℝ := (poly k b).eval y
lemma coeffR_zero (k b : ℕ) : coeffR k b 0=1 := by simp [coeffR,coeffQ]
lemma coeffR_succ (k b r : ℕ) : coeffR k b (r+1) =
  -(coeffR k b r)*((k:ℝ)-r)*((k:ℝ)+b+2+r)/((r+1:ℝ)*(r+2)) := by
  simp [coeffR,coeffQ]
lemma coeffR_recur (k b r : ℕ) :
    ((r+1:ℝ)*(r+2))*coeffR k b (r+1) +
      ((k:ℝ)*(k+b+2)-(r:ℝ)*(r+b+2))*coeffR k b r=0 := by
  rw [coeffR_succ]
  field_simp
  ring
lemma coeffR_vanish (k b r : ℕ) (h : k<r) : coeffR k b r=0 := by
  induction r with
  | zero=>omega
  | succ r ih =>
    rw [coeffR_succ]
    by_cases e : k=r
    · subst r; ring
    · rw [ih (by omega)]; ring
lemma poly_coeff (k b r : ℕ) : (poly k b).coeff r=coeffR k b r := by
  rw [poly,finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h : r∈range (k+1)
  · rw [Finset.sum_eq_single r]
    · simp
    · intro j hj hjr; simp [Ne.symm hjr]
    · exact fun hn=>(hn h).elim
  · rw [sum_eq_zero (fun j hj => if_neg (by intro e; subst j; exact h hj))]
    symm; exact coeffR_vanish k b r (by simpa using h)
lemma F_zero (k b : ℕ) : F k b 0=1 := by
  rw [F,← coeff_zero_eq_eval_zero,poly_coeff,coeffR_zero]
lemma F_eval (k b : ℕ) (x : ℝ) :
    F k b x=∑ r∈range (k+1),coeffR k b r*x^r := by simp [F,poly,eval_finsetSum]
lemma F_deriv (k b : ℕ) (x : ℝ) :
  HasDerivAt (F k b) ((poly k b).derivative.eval x) x := (poly k b).hasDerivAt x
lemma F_second (k b : ℕ) (x : ℝ) :
  HasDerivAt (fun y=> (poly k b).derivative.eval y) ((poly k b).derivative.derivative.eval x) x :=
  (poly k b).derivative.hasDerivAt x
end
end Tk
