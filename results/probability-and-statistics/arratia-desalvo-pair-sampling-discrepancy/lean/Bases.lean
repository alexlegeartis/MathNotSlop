import MomentBase

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology
namespace PairSampling

def finiteBase (n:ℕ) (hn:0<n) : Base where
  f:=fun t=>(1+t)^(n-1)*Real.exp (-(n:ℝ)*t)
  g:=fun t=>(n:ℝ)-((n-1:ℕ):ℝ)/(1+t)
  cont:=by fun_prop
  gmeas:=by fun_prop
  pos:=fun t ht=>mul_pos (pow_pos (by linarith) _) (Real.exp_pos _)
  le_one:=by
    intro t ht
    have H := pow_le_pow_left₀ (show 0≤1+t by linarith) (show 1+t≤Real.exp t by linarith [Real.add_one_le_exp t]) (n-1)
    have H' := mul_le_mul_of_nonneg_right H (Real.exp_pos (-(n:ℝ)*t)).le
    rw [←Real.exp_nat_mul,←Real.exp_add] at H'
    refine H'.trans (Real.exp_le_one_iff.mpr ?_)
    have hn' : ((n-1:ℕ):ℝ)≤n := by exact_mod_cast Nat.sub_le n 1
    nlinarith [mul_le_mul_of_nonneg_right hn' ht]
  deriv:=by
    intro t ht
    have hp : (1+t)≠0:=by linarith
    have H1 := ((hasDerivAt_id t).const_add (1:ℝ)).pow (n-1)
    have H2 := ((hasDerivAt_id t).const_mul (-(n:ℝ))).exp
    have H:=H1.mul H2
    simp only [id_eq,mul_one] at H
    have he : (((n-1:ℕ):ℝ)*(1+t)^(n-1-1))= ((n-1:ℕ):ℝ)/(1+t)*(1+t)^(n-1) := by
      by_cases h:n-1=0
      · simp [h]
      · have hpow : (1+t)^(n-1)=(1+t)^(n-1-1)*(1+t):=by conv_lhs => rw [show n-1=n-1-1+1 by omega,pow_succ]
        rw [hpow]; field_simp [hp]
    rw [he] at H
    simp only [Pi.pow_apply] at H
    have he' : -((n:ℝ)-((n-1:ℕ):ℝ)/(1+t))*((1+t)^(n-1)*Real.exp (-(n:ℝ)*t)) = ((n-1:ℕ):ℝ)/(1+t)*(1+t)^(n-1)*Real.exp (-(n:ℝ)*t)+(1+t)^(n-1)*(Real.exp (-(n:ℝ)*t)*(-n:ℝ)) := by ring
    rw [he']; exact H
  gmono:=by
    intro t ht u hu htu
    change 0≤t at ht; change 0≤u at hu
    have H : ((n-1:ℕ):ℝ)/(1+u)≤((n-1:ℕ):ℝ)/(1+t):=div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    linarith
  gnonneg:=by
    intro t ht
    have H : ((n-1:ℕ):ℝ)/(1+t)≤(n:ℝ):=(div_le_iff₀ (by linarith : 0<1+t)).mpr (by nlinarith [show ((n-1:ℕ):ℝ)≤n by exact_mod_cast Nat.sub_le n 1])
    linarith
  linearBound:=by
    refine ⟨n,by positivity,?_⟩
    intro t ht
    have H:0≤((n-1:ℕ):ℝ)/(1+t):=by positivity
    nlinarith [mul_nonneg (show 0≤(n:ℝ) by positivity) ht]

def dustBase : Base where
  f:=fun t=>Real.exp (-t^2/2)
  g:=id
  cont:=by fun_prop
  gmeas:=measurable_id
  pos:=fun _ _=>Real.exp_pos _
  le_one:=fun t _=>Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
  deriv:=by
    intro t ht
    have H:=((((hasDerivAt_id t).pow 2).neg).div_const 2).exp
    change HasDerivAt (fun x:ℝ=>Real.exp (-x^2/2)) (Real.exp (-t^2/2)*(-(2*t^1*1)/2)) t at H
    have he : -(id t)*Real.exp (-t^2/2)=Real.exp (-t^2/2)*(-(2*t^1*1)/2):=by simp; ring
    rw [he]; exact H
  gmono:=fun _ _ _ _ h=>h
  gnonneg:=fun _ h=>h
  linearBound:=⟨1,by norm_num,fun t ht=>by simp⟩
end PairSampling
