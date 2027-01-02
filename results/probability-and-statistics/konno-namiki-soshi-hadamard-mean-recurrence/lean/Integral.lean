import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Real MeasureTheory
namespace ScalarWalk
lemma reciprocal (a b : ℝ) (h : |b| < a) :
    (∫ t : ℝ in 0..2*π, 1/(a+b*cos t)) = 2*π / √(a^2-b^2) := by
  let r := √(a^2-b^2)
  have ha : 0<a := (abs_nonneg _).trans_lt h
  have hp : 0<a^2-b^2 := by
    have hprod := mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg ha (abs_nonneg b))
    nlinarith [sq_abs b]
  have hr : 0<r := Real.sqrt_pos.2 hp
  have er : r^2=a^2-b^2 := Real.sq_sqrt hp.le
  have pos (t : ℝ) : 0 < a+b*cos t := by
    have hh := mul_le_of_le_one_right (abs_nonneg b) (abs_cos_le_one t)
    rw [← abs_mul] at hh
    linarith [neg_abs_le (b*cos t)]
  let D := fun t => a+r+b*cos t
  let N := fun t => b*sin t
  let F := fun t => (t-2*arctan (N t/D t))/r
  have der (t : ℝ) : HasDerivAt F (1/(a+b*cos t)) t := by
    have hd : 0<D t := by unfold D; linarith [pos t]
    have dn := (Real.hasDerivAt_sin t).const_mul b
    have dd := ((Real.hasDerivAt_cos t).const_mul b).const_add (a+r)
    have hh := ((hasDerivAt_id' t).sub (((dn.div dd hd.ne').arctan).const_mul 2)).div_const r
    have den : (D t)^2+(N t)^2 = 2*(a+r)*(a+b*cos t) := by
      unfold D N
      nlinarith only [er,congrArg (fun x : ℝ => b^2*x) (sin_sq_add_cos_sq t)]
    have num : b*cos t*D t-N t*(b * -sin t)=(a+r)*(a+b*cos t-r) := by
      unfold D N
      nlinarith only [er,congrArg (fun x : ℝ => b^2*x) (sin_sq_add_cos_sq t)]
    have eq : 1/(1+(N t/D t)^2)*((b*cos t*D t-N t*(b * -sin t))/(D t)^2) =
        (a+b*cos t-r)/(2*(a+b*cos t)) := by
      have aux : 1+(N t/D t)^2 = ((D t)^2+(N t)^2)/(D t)^2 := by
        rw [add_div,div_self (pow_ne_zero 2 hd.ne'),div_pow]
      rw [num,aux,den]
      have := pos t
      have hp' : 0 < a+r := by linarith
      field_simp
      <;> ring
    refine hh.congr_deriv ?_
    symm
    change 1/(a+b*cos t) = (1-2*(1/(1+(N t/D t)^2)*
      ((b*cos t*D t-N t*(b * -sin t))/(D t)^2)))/r
    rw [eq]
    have := pos t
    field_simp
    <;> ring
  have hc : Continuous (fun t => 1/(a+b*cos t)) :=
    continuous_const.div (continuous_const.add (continuous_const.mul continuous_cos)) (fun t => (pos t).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => der x)
    (hc.intervalIntegrable _ _)]
  simp [F,N,r]
end ScalarWalk
