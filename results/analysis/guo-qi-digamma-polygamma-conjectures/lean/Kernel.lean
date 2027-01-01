import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
namespace QiKernel
open Set Real
set_option backward.isDefEq.respectTransparency false
lemma inc {a : ℝ} (ha : 0 < a) : StrictMonoOn (fun t : ℝ => t*(1-exp (-a/t))) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _) ?_ ?_
  · intro t ht
    have h : t ≠ 0 := (mem_Ioi.mp ht).ne'
    exact (by fun_prop : ContinuousAt (fun t : ℝ => t*(1-exp (-a/t))) t).continuousWithinAt
  · intro t ht
    have h : 0 < t := interior_subset ht
    have A : HasDerivAt (fun y : ℝ => -a/y) (a/t^2) t := by
      have E := (hasDerivAt_const t (-a)).div (hasDerivAt_id' t) h.ne'
      simp only [zero_mul,one_mul,mul_one,zero_sub,neg_neg] at E
      exact E
    have E := (hasDerivAt_id' t).mul (A.exp.const_sub 1)
    have E' : HasDerivAt (fun y : ℝ => y*(1-exp (-a/y))) (1*(1-exp (-a/t))+t*(-(exp (-a/t)*(a/t^2)))) t := E
    rw [E'.deriv]
    have hp : 0 < a/t := by positivity
    have he := add_one_lt_exp hp.ne'
    have he2 := mul_lt_mul_of_pos_right he (exp_pos (-(a/t)))
    rw [← exp_add,add_neg_cancel,exp_zero] at he2
    rw [neg_div,← mul_div_assoc]
    field_simp [h.ne'] at *
    nlinarith

lemma aux {x : ℝ} (hx : 0 < x) : 0 < (x-2)*exp x + x + 2 := by
  have hm : StrictMonoOn (fun y : ℝ => (y-2)*exp y+y+2) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) (by fun_prop) ?_
    intro y hy
    rw [interior_Ici] at hy
    have h : 0 < y := hy
    have d := hasDerivAt_id' y
    have A : HasDerivAt (fun z : ℝ => (z-2)*exp z+z+2) (1*exp y+(y-2)*(exp y*1)+1) y := ((((d.sub_const 2).mul d.exp).add d).add_const 2)
    rw [A.deriv]
    have he := mul_lt_mul_of_pos_right (add_one_lt_exp (neg_ne_zero.mpr h.ne')) (exp_pos y)
    rw [exp_neg, inv_mul_cancel₀ (exp_pos y).ne'] at he
    linarith
  have Q := hm (show (0:ℝ)∈Ici 0 by simp) hx.le hx
  norm_num at Q; exact Q

noncomputable def slope (a t : ℝ) := a*exp (a/t)/(t^2*(exp (a/t)-1)^2)
lemma first {a t : ℝ} (ha : 0 < a) (ht : 0 < t) : HasDerivAt (fun y => 1/(exp (a/y)-1)) (slope a t) t := by
  have h : 0 < exp (a/t)-1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  have A : HasDerivAt (fun y : ℝ => a/y) (-a/t^2) t := by
    have E := (hasDerivAt_const t a).div (hasDerivAt_id' t) ht.ne'
    simp only [zero_mul,mul_one,zero_sub] at E
    exact E
  have E := (hasDerivAt_const t (1:ℝ)).div (A.exp.sub_const 1) h.ne'
  have E' : HasDerivAt (fun y : ℝ => 1/(exp (a/y)-1)) ((0*(exp (a/t)-1)-1*(exp (a/t)*(-a/t^2)))/(exp (a/t)-1)^2) t := E
  convert E' using 1
  unfold slope; field_simp [ht.ne',h.ne'] <;> ring

set_option maxHeartbeats 800000 in
lemma conv {a : ℝ} (ha : 0 < a) : StrictConvexOn ℝ (Ioi 0) (fun t : ℝ => 1/(exp (a/t)-1)) := by
  have hm : StrictMonoOn (slope a) (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi _) ?_ ?_
    · intro t ht
      have ht' : 0 < t := ht
      have h : 0 < exp (a/t)-1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
      unfold slope
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
    · intro t ht
      have ht' : 0 < t := interior_subset ht
      have h : 0 < exp (a/t)-1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
      have d := hasDerivAt_id' t
      have A : HasDerivAt (fun y : ℝ => a/y) (-a/t^2) t := by
        have E := (hasDerivAt_const t a).div d ht'.ne'
        simp only [zero_mul,mul_one,zero_sub] at E
        exact E
      have e := A.exp
      have hn : (t^2*(exp (a/t)-1)^2) ≠ 0 := (mul_pos (pow_pos ht' 2) (pow_pos h 2)).ne'
      have hd := (e.const_mul a).div ((d.pow 2).mul ((e.sub_const 1).pow 2)) hn
      have E : HasDerivAt (slope a) (a*(exp (a/t)*(-a/t^2))*(t^2*(exp (a/t)-1)^2)/(t^2*(exp (a/t)-1)^2)^2 - (a*exp (a/t))*(2*t*(exp (a/t)-1)^2+t^2*(2*(exp (a/t)-1)*(exp (a/t)*(-a/t^2))))/(t^2*(exp (a/t)-1)^2)^2) t := by
        have E' : HasDerivAt (slope a) ((a*(exp (a/t)*(-a/t^2))*(t^2*(exp (a/t)-1)^2)-(a*exp (a/t))*(2*t*(exp (a/t)-1)^2+t^2*(2*(exp (a/t)-1)*(exp (a/t)*(-a/t^2)))))/(t^2*(exp (a/t)-1)^2)^2) t := by
          simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at hd
          exact hd
        convert E' using 1 <;> ring
      rw [E.deriv]
      have hp := aux (show 0 < a/t by positivity)
      have heu : 0 < a * exp (a/t) * ((a/t-2)*exp (a/t)+a/t+2) / (t^3*(exp (a/t)-1)^3) := by positivity
      convert heu using 1
      field_simp [ht'.ne',h.ne'] <;> ring
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi _) (fun t ht =>
    (first ha ht).continuousAt.continuousWithinAt) ?_
  · rw [interior_Ioi]
    intro x hx y hy hxy
    rw [(first ha hx).deriv,(first ha hy).deriv]
    exact hm hx hy hxy
end QiKernel
