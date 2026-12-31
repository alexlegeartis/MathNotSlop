import BlaschkeEval
import Mathlib.Algebra.Polynomial.Roots
namespace BN
open Polynomial Complex Set

noncomputable def K (n : Nat) (a : ℝ) : ℝ := (1-a^2)*a^(2*n)
noncomputable def D (a : ℝ) : Polynomial ℝ := C (1+a^2)+C (2*a)*X
noncomputable def N (n : Nat) (a : ℝ) : Polynomial ℝ :=
  C (2*a-a*K n a)*T n + T (n-1) + C (a^2-K n a)*T (n+1)

theorem zw_one (θ : ℝ) : z θ*w θ=1 := by
  unfold z w
  rw [← Complex.exp_add]
  push_cast
  rw [show (θ:ℂ)*I+(-θ:ℂ)*I=0 by ring,Complex.exp_zero]

theorem wpow_re (n : Nat) (θ : ℝ) : (w θ^n).re = Real.cos ((n:ℝ)*θ) := by
  change (z (-θ)^n).re=_
  rw [zpow_re,mul_neg,Real.cos_neg]

theorem zw_sum (θ : ℝ) : z θ+w θ = ((2*Real.cos θ:ℝ):ℂ) := by
  apply Complex.ext
  · rw [Complex.add_re,show (z θ).re=Real.cos θ by simpa using zpow_re 1 θ,
      show (w θ).re=Real.cos θ by simpa using wpow_re 1 θ]
    rw [Complex.ofReal_re]
    ring
  · change (z θ).im+(z (-θ)).im=0
    unfold z
    rw [Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_im,Real.sin_neg]
    ring

theorem denom_prod (a θ : ℝ) :
    (1+(a:ℂ)*w θ)*(1+(a:ℂ)*z θ) = (((D a).eval (Real.cos θ):ℝ):ℂ) := by
  simp only [D,eval_add,eval_mul,eval_C,eval_X]
  push_cast
  calc
    _ = 1+(a:ℂ)*(z θ+w θ)+(a:ℂ)^2*(z θ*w θ) := by ring
    _ = _ := by rw [zw_sum,zw_one]; push_cast; ring

theorem zw_cancel₁ (n : Nat) (hn : 1≤n) (θ : ℝ) :
    z θ^n*w θ=z θ^(n-1) := by
  rw [show n=n-1+1 by omega, pow_succ]
  rw [mul_assoc,zw_one,mul_one]
  congr 1 <;> omega

theorem zw_cancel₂ (n : Nat) (θ : ℝ) :
    z θ^n*w θ^(2*n+1)=w θ^(n+1) := by
  rw [show 2*n+1=n+(n+1) by omega,pow_add,←mul_assoc,←mul_pow,zw_one,one_pow,one_mul]

theorem rational_Q (n : Nat) (hn : 1≤n) (a θ : ℝ) :
    (((D a).eval (Real.cos θ):ℝ):ℂ)*Q n a θ =
     (2*(a:ℂ))*z θ^n + z θ^(n-1) + (a:ℂ)^2*z θ^(n+1)
       - (K n a:ℂ)*(w θ^(n+1)+(a:ℂ)*w θ^n) := by
  rw [←denom_prod,Q]
  have H := series_factor (2*n) a (w θ)
  have he : (-(a:ℂ)*w θ)^(2*n)=(a:ℂ)^(2*n)*w θ^(2*n) := by
    rw [mul_pow,pow_mul (-(a:ℂ)),pow_mul (a:ℂ),show (-(a:ℂ))^2=(a:ℂ)^2 by ring]
  -- Use the even exponent directly.
  rw [he] at H
  have H₁ : z θ^n*((a:ℂ)+w θ)*(1+(a:ℂ)*z θ) =
        2*(a:ℂ)*z θ^n + z θ^(n-1)+(a:ℂ)^2*z θ^(n+1) := by
    calc
      _ = (a:ℂ)*z θ^n+z θ^n*w θ+(a:ℂ)^2*z θ^n*z θ+
          (a:ℂ)*z θ^n*(z θ*w θ) := by ring
      _ = _ := by rw [zw_cancel₁ n hn θ,zw_one,pow_succ]; ring
  have H₂ : z θ^n*(1-(a:ℂ)^2)*w θ*((a:ℂ)^(2*n)*w θ^(2*n))*
      (1+(a:ℂ)*z θ) = (K n a:ℂ)*(w θ^(n+1)+(a:ℂ)*w θ^n) := by
    simp only [K]
    push_cast
    calc
      _ = ((1-(a:ℂ)^2)*(a:ℂ)^(2*n))*(z θ^n*w θ^(2*n+1))*
          (1+(a:ℂ)*z θ) := by rw [pow_succ]; ring
      _ = ((1-(a:ℂ)^2)*(a:ℂ)^(2*n))*(w θ^(n+1)+(a:ℂ)*w θ^n*(z θ*w θ)) := by
        rw [zw_cancel₂,pow_succ]; ring
      _ = _ := by rw [zw_one,mul_one]
  calc
    _ = z θ^n*((1+(a:ℂ)*w θ)*S (2*n) a (w θ))*(1+(a:ℂ)*z θ) := by ring
    _ = _ := by rw [H]; rw [show z θ^n*((a:ℂ)+w θ-(1-(a:ℂ)^2)*w θ*
          ((a:ℂ)^(2*n)*w θ^(2*n)))*(1+(a:ℂ)*z θ) =
        z θ^n*((a:ℂ)+w θ)*(1+(a:ℂ)*z θ) -
          z θ^n*(1-(a:ℂ)^2)*w θ*((a:ℂ)^(2*n)*w θ^(2*n))*(1+(a:ℂ)*z θ) by ring,
          H₁,H₂]

theorem rational_real (n : Nat) (hn : 1≤n) (a θ : ℝ) :
    (D a).eval (Real.cos θ)*(Q n a θ).re = (N n a).eval (Real.cos θ) := by
  have H := congrArg Complex.re (rational_Q n hn a θ)
  rw [show 2*(a:ℂ)=((2*a:ℝ):ℂ) by push_cast; ring,
      show (a:ℂ)^2=((a^2:ℝ):ℂ) by push_cast; ring] at H
  simp only [Complex.add_re,Complex.sub_re,re_real_mul,zpow_re,wpow_re] at H
  simp only [N,eval_add,eval_mul,eval_C,T_cos]
  convert H using 1 <;> ring

theorem rational_polynomial (n : Nat) (hn : 1≤n) (a : ℝ) (ha : 0≤a) :
    D a*C (1+err n a)*P n a=N n a := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Icc_infinite (show (-1:ℝ)<1 by norm_num)).mono
  intro x hx
  have hθ : Real.cos (Real.arccos x)=x := Real.cos_arccos hx.1 hx.2
  have H := rational_real n hn a (Real.arccos x)
  have he : 1+err n a≠0 := by linarith [err_nonneg n a ha]
  simp only [Set.mem_setOf_eq,eval_mul,eval_C]
  rw [← hθ,P_cos_Q]
  rw [mul_assoc, mul_div_cancel₀ _ he]
  exact H

#print axioms rational_polynomial
end BN
