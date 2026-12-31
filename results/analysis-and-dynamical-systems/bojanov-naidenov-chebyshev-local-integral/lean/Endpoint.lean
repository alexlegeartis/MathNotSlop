import RationalIdentity
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
namespace BN
open Polynomial

theorem T_deriv_sin (m : Nat) (θ : ℝ) :
    (T m).derivative.eval (Real.cos θ)*Real.sin θ=(m:ℝ)*Real.sin ((m:ℝ)*θ) := by
  have H := ((T m).hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
  have G := (Real.hasDerivAt_cos ((m:ℝ)*θ)).comp θ ((hasDerivAt_id θ).const_mul (m:ℝ))
  have eqf : ((fun q : ℝ => (T m).eval q) ∘ Real.cos) =
      (Real.cos ∘ fun q : ℝ => (m:ℝ)*q) := by funext x; exact T_cos m x
  rw [eqf] at H
  have he := H.unique G
  linarith

noncomputable def signN (n : Nat) : ℝ := (-1)^n

theorem signN_sq (n : Nat) : signN n * signN n=1 := by
  unfold signN
  rw [←mul_pow]
  simp

theorem signN_abs (n : Nat) : |signN n|=1 := by simp [signN,abs_pow]

theorem endpoint_T (n : Nat) (hn : 1≤n) (θ : ℝ)
    (hs : Real.sin ((n:ℝ)*θ)=0)
    (hc : Real.cos ((n:ℝ)*θ)=signN n) :
    (T n).eval (Real.cos θ)=signN n ∧
    (T (n-1)).eval (Real.cos θ)=signN n*Real.cos θ ∧
    (T (n+1)).eval (Real.cos θ)=signN n*Real.cos θ := by
  simp only [T_cos]
  have hp : ((n+1:Nat):ℝ)*θ=(n:ℝ)*θ+θ := by push_cast; ring
  have hm : ((n-1:Nat):ℝ)*θ=(n:ℝ)*θ-θ := by rw [Nat.cast_sub hn]; push_cast; ring
  rw [hp,hm,Real.cos_add,Real.cos_sub,hs,hc]
  simp

theorem endpoint_deriv (n : Nat) (hn : 1≤n) (θ : ℝ)
    (hsθ : 0<Real.sin θ)
    (hs : Real.sin ((n:ℝ)*θ)=0)
    (hc : Real.cos ((n:ℝ)*θ)=signN n) :
    (T n).derivative.eval (Real.cos θ)=0 ∧
    (T (n-1)).derivative.eval (Real.cos θ)= -((n:ℝ)-1)*signN n ∧
    (T (n+1)).derivative.eval (Real.cos θ)= ((n:ℝ)+1)*signN n := by
  have hp : ((n+1:Nat):ℝ)*θ=(n:ℝ)*θ+θ := by push_cast; ring
  have hm : ((n-1:Nat):ℝ)*θ=(n:ℝ)*θ-θ := by rw [Nat.cast_sub hn]; push_cast; ring
  have H₀ := T_deriv_sin n θ
  rw [hs,mul_zero] at H₀
  have H₁ := T_deriv_sin (n-1) θ
  rw [hm,Real.sin_sub,hs,hc,Nat.cast_sub hn] at H₁
  have H₂ := T_deriv_sin (n+1) θ
  rw [hp,Real.sin_add,hs,hc,Nat.cast_add] at H₂
  refine ⟨(mul_eq_zero.mp H₀).resolve_right (ne_of_gt hsθ), ?_, ?_⟩
  · apply (mul_left_inj' (ne_of_gt hsθ)).mp
    convert H₁ using 1 <;> ring
  · apply (mul_left_inj' (ne_of_gt hsθ)).mp
    convert H₂ using 1 <;> ring

theorem D_eval (a x : ℝ) : (D a).eval x=1+a^2+2*a*x := by simp [D]
theorem D_deriv (a x : ℝ) : (D a).derivative.eval x=2*a := by simp only [D,derivative_add,derivative_C,derivative_mul,derivative_X,zero_mul,zero_add,mul_one,eval_C]
theorem N_endpoint (n : Nat) (hn : 1≤n) (a θ : ℝ)
    (hs : Real.sin ((n:ℝ)*θ)=0)
    (hc : Real.cos ((n:ℝ)*θ)=signN n) :
    (N n a).eval (Real.cos θ)=
      signN n*(2*a+(1+a^2)*Real.cos θ-K n a*(a+Real.cos θ)) := by
  obtain ⟨h₀,h₁,h₂⟩ := endpoint_T n hn θ hs hc
  simp only [N,eval_add,eval_mul,eval_C,h₀,h₁,h₂]
  ring

theorem N_deriv_endpoint (n : Nat) (hn : 1≤n) (a θ : ℝ)
    (hsθ : 0<Real.sin θ) (hs : Real.sin ((n:ℝ)*θ)=0)
    (hc : Real.cos ((n:ℝ)*θ)=signN n) :
    (N n a).derivative.eval (Real.cos θ)=
      signN n*(-(n:ℝ)*(1-a^2)+(1+a^2)-K n a*((n:ℝ)+1)) := by
  obtain ⟨h₀,h₁,h₂⟩ := endpoint_deriv n hn θ hsθ hs hc
  simp only [N,derivative_add,derivative_mul,derivative_C,zero_mul,zero_add,eval_add,eval_mul,
    eval_C,h₀,h₁,h₂]
  ring

theorem rational_derivative (n : Nat) (hn : 1≤n) (a x : ℝ) (ha : 0≤a) :
    (1+err n a)*(P n a).derivative.eval x*((D a).eval x)^2 =
        (N n a).derivative.eval x*(D a).eval x - (2*a)*(N n a).eval x := by
  have h := rational_polynomial n hn a ha
  have he := congrArg (fun p : Polynomial ℝ => p.eval x) h
  have hd := congrArg (fun p : Polynomial ℝ => p.derivative.eval x) h
  simp only [eval_mul,eval_C] at he
  simp only [derivative_mul,derivative_C,mul_zero,add_zero,eval_mul,eval_add,eval_C,D_deriv] at hd
  calc
    _ = ((2*a*(1+err n a)*(P n a).eval x +
             (D a).eval x*(1+err n a)*(P n a).derivative.eval x)*(D a).eval x -
            (2*a)*((D a).eval x*(1+err n a)*(P n a).eval x)) := by ring
    _ = _ := by rw [hd,he]

theorem endpoint_slope_lower (n : Nat) (hn : 1≤n) (a θ : ℝ)
    (ha : 0≤a) (ha1 : a≤1) (hsθ : 0<Real.sin θ)
    (hs : Real.sin ((n:ℝ)*θ)=0) (hc : Real.cos ((n:ℝ)*θ)=signN n)
    (hax : a+Real.cos θ≤0) (hD : 0<(D a).eval (Real.cos θ)) :
    (n:ℝ)*(1-a^2)*(D a).eval (Real.cos θ)-(1-a^2)^2 ≤
        (1+err n a)*|(P n a).derivative.eval (Real.cos θ)| *((D a).eval (Real.cos θ))^2 := by
  let x := Real.cos θ
  let d := (D a).eval x
  let p := (P n a).derivative.eval x
  let k := K n a
  have hd : d=1+a^2+2*a*x := D_eval a x
  have H := rational_derivative n hn a x ha
  rw [N_endpoint n hn a θ hs hc,N_deriv_endpoint n hn a θ hsθ hs hc] at H
  change (1+err n a)*p*d^2 =
    signN n*(-(n:ℝ)*(1-a^2)+(1+a^2)-k*((n:ℝ)+1))*d -
      2*a*(signN n*(2*a+(1+a^2)*x-k*(a+x))) at H
  have H' := congrArg (fun v : ℝ => -signN n*v) H
  have heq : -signN n*((1+err n a)*p*d^2)=
     (n:ℝ)*(1-a^2)*d-(1-a^2)^2+k*((n:ℝ)+1)*d-2*a*k*(a+x) := by
    calc
      _ = -signN n*(signN n*(-(n:ℝ)*(1-a^2)+(1+a^2)-k*((n:ℝ)+1))*d -
        2*a*(signN n*(2*a+(1+a^2)*x-k*(a+x)))) := H'
      _ = -(signN n*signN n)*((-(n:ℝ)*(1-a^2)+(1+a^2)-k*((n:ℝ)+1))*d-
          2*a*(2*a+(1+a^2)*x-k*(a+x))) := by ring
      _ = _ := by rw [signN_sq,hd]; ring
  have hdpos : 0<d := hD
  have hk : 0≤k := mul_nonneg (by nlinarith) (pow_nonneg ha _)
  have he : 0≤1+err n a := by linarith [err_nonneg n a ha]
  have hprod : 0≤k*((n:ℝ)+1)*d := by positivity
  have hneg : 2*a*k*(a+x)≤0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hax
  have hsign : -signN n*p≤|p| := by
    calc
      _ ≤ |-signN n*p| := le_abs_self _
      _ = |p| := by rw [abs_mul,abs_neg,signN_abs,one_mul]
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsign he) (sq_nonneg d)
  change _ ≤ (1+err n a)*|p| *d^2
  rw [show (1+err n a)*(-signN n*p)*d^2=-signN n*((1+err n a)*p*d^2) by ring,heq] at hmul
  exact le_trans (by linarith) hmul

#print axioms T_deriv_sin
#print axioms rational_derivative
#print axioms endpoint_slope_lower
end BN
