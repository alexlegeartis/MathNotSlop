import Model
import Mathlib.Analysis.Convex.Deriv
open Real Set
namespace Matejicka
private theorem den {x : ℝ} (h : 0<x) : 0 < 1-exp (-x) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr h))
theorem k_pos {x : ℝ} (h : 0<x) : 0 < k x := div_pos h (den h)

private theorem num (x : ℝ) (hx : 0<x) : 0 ≤ x-2+(x+2)*exp (-x) := by
  let f := fun t : ℝ => t-2+(t+2)*exp (-t)
  have D (t : ℝ) : HasDerivAt f (1-(t+1)*exp (-t)) t := by
    have H := hasDerivAt_id' t
    unfold f
    convert (H.sub_const 2).add ((H.add_const 2).mul H.neg.exp) using 1 <;> first | rfl | (simp only [id_eq, Function.comp_apply, Pi.neg_apply, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]; ring)
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t _ => (D t).continuousAt.continuousWithinAt
    · exact fun t _ => (D t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(D t).deriv,exp_neg,← div_eq_mul_inv,sub_nonneg,div_le_iff₀ (exp_pos t),one_mul]
      exact add_one_le_exp t
  have h0 : f 0=0 := by norm_num [f]
  exact h0 ▸ hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx.le

theorem k_convex : ConvexOn ℝ (Ioi 0) k := by
  let g := fun t : ℝ => (1-(t+1)*exp (-t))/(1-exp (-t))^2
  have D (t : ℝ) (ht : 0<t) : HasDerivAt k (g t) t := by
    have H := hasDerivAt_id' t
    unfold k g
    convert H.div (H.neg.exp.const_sub 1) (den ht).ne' using 1 <;> first | rfl | (simp only [id_eq, Function.comp_apply, Pi.neg_apply, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]; ring)
  have E (t : ℝ) (ht : 0<t) : HasDerivAt g
      (exp (-t)*(t-2+(t+2)*exp (-t))/(1-exp (-t))^3) t := by
    have H := hasDerivAt_id' t
    have hn := (den ht).ne'
    unfold g
    convert (((H.add_const 1).mul H.neg.exp).const_sub 1).div
      ((H.neg.exp.const_sub 1).pow 2) (pow_ne_zero 2 hn) using 1 <;> first | rfl | (simp only [id_eq, Function.comp_apply, Pi.neg_apply, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]; field_simp [hn]; ring)
  have mg : MonotoneOn g (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun t ht => (E t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (E t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have h : 0<t := interior_subset ht
      rw [(E t h).deriv]
      exact div_nonneg (mul_nonneg (exp_pos _).le (num t h)) (pow_nonneg (den h).le _)
  apply MonotoneOn.convexOn_of_deriv (convex_Ioi _)
  · exact fun t ht => (D t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (D t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioi.interior_eq]
    intro x hx y hy hxy
    rw [(D x hx).deriv,(D y hy).deriv]
    exact mg hx hy hxy
end Matejicka
