import PolyBase
open Polynomial
namespace Tk
noncomputable section
/-- The normalized Jacobi polynomial satisfies its shifted differential equation. -/
lemma poly_ode (k b : ℕ) :
    X*(poly k b).derivative.derivative - X^2*(poly k b).derivative.derivative +
      C 2*(poly k b).derivative - C ((b:ℝ)+3)*(X*(poly k b).derivative) +
      C ((k:ℝ)*(k+b+2))*poly k b = 0 := by
  ext r
  cases r with
  | zero =>
    simp only [coeff_add,coeff_sub,coeff_X_mul_zero,coeff_X_pow_mul',coeff_C_mul,
      coeff_derivative,poly_coeff,coeff_zero]
    norm_num
    have H := coeffR_recur k b 0
    norm_num at H
    linear_combination H
  | succ r =>
    cases r with
    | zero =>
      simp only [coeff_add,coeff_sub,coeff_X_mul,coeff_X_pow_mul',coeff_C_mul,
        coeff_derivative,poly_coeff,coeff_zero]
      norm_num
      have H := coeffR_recur k b 1
      norm_num at H
      linear_combination H
    | succ r =>
      simp only [coeff_add,coeff_sub,coeff_X_mul,coeff_X_pow_mul',coeff_C_mul,
        coeff_derivative,poly_coeff,coeff_zero]
      rw [if_pos (by omega : 2≤r+1+1)]
      rw [show r+1+1-2=r by omega]
      push_cast
      have H := coeffR_recur k b (r+1+1)
      push_cast at H
      linear_combination H
lemma F_ode (k b : ℕ) (y : ℝ) :
    y*(1-y)*(poly k b).derivative.derivative.eval y +
      (2-((b:ℝ)+3)*y)*(poly k b).derivative.eval y +
      (k:ℝ)*(k+b+2)*F k b y=0 := by
  have H := congrArg (fun p : Polynomial ℝ=>p.eval y) (poly_ode k b)
  simp only [eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_zero] at H
  unfold F
  linear_combination H
end
end Tk
