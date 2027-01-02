import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic
noncomputable section
open Real
namespace QiScalar
def Fn (c : ℝ) (n : ℕ) (t : ℝ) :=
 (c^n*exp (c*t)+6*(2*c)^n*exp (2*c*t)+(3*c)^n*exp (3*c*t))/2
theorem Fn_deriv (c : ℝ) (n : ℕ) (t : ℝ) : HasDerivAt (Fn c n) (Fn c (n+1) t) t := by
  have e (a : ℝ) := ((hasDerivAt_id' t).const_mul a).exp
  convert ((((e c).const_mul (c^n)).add ((e (2*c)).const_mul (6*(2*c)^n))).add
    ((e (3*c)).const_mul ((3*c)^n))).div_const 2 using 1 <;> first | rfl | (unfold Fn; ring)
lemma Fn_iter (c : ℝ) (n : ℕ) : iteratedDeriv n (Fn c 0) = Fn c n := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ,ih]; exact funext fun t => (Fn_deriv c n t).deriv
lemma Fn_pos (c t : ℝ) : 0 < Fn c 0 t := by simp only [Fn,pow_zero]; positivity
lemma Fn_sign (n : ℕ) (t : ℝ) : 0 < iteratedDeriv n (Fn 1 0) t ∧
    0 < (-1:ℝ)^n * iteratedDeriv n (Fn (-1) 0) t := by
  rw [Fn_iter,Fn_iter]
  constructor
  · unfold Fn; positivity
  · have e : (-1:ℝ)^n * Fn (-1) n t = Fn 1 n (-t) := by
      unfold Fn
      rw [mul_pow 2 (-1),mul_pow 3 (-1)]
      simp only [mul_one, one_pow, mul_neg,one_mul,neg_mul]
      have he : (-1:ℝ)^n * (-1:ℝ)^n=1 := by rw [← mul_pow]; norm_num
      linear_combination (exp (-t) + 6*2^n*exp (-(2*t)) + 3^n*exp (-(3*t)))/2 * he
    rw [e]; unfold Fn; positivity
def N (c t : ℝ) := Fn c 0 t ^ 2 * Fn c 3 t - 3*Fn c 0 t*Fn c 1 t*Fn c 2 t + 2*Fn c 1 t^3
lemma Fn_at {c t : ℝ} (n : ℕ) :
    Fn c n t = (c^n*exp (c*t)+6*(2*c)^n*exp (c*t)^2+(3*c)^n*exp (c*t)^3)/2 := by
  unfold Fn
  rw [mul_assoc 2 c t,mul_assoc 3 c t,← Real.exp_nat_mul,← Real.exp_nat_mul]
  norm_num
lemma N_sign : 0 < N 1 (log 2) ∧ N 1 (-log 2) < 0 ∧
    0 < N (-1) (log 2) ∧ N (-1) (-log 2) < 0 := by
  norm_num [N,Fn_at,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]
end QiScalar
