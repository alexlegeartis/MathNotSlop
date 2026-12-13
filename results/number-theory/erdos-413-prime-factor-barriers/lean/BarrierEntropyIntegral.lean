import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open Filter Topology MeasureTheory intervalIntegral
namespace OSP.Erdos413

theorem integral_barrier_entropy :
    (∫ x in (0:ℝ)..1, -(x * Real.log x)) = 1/4 := by
  let f (x : ℝ) : ℝ := x^2/4 - (x*(x*Real.log x))/2
  have hc : Continuous f := by
    unfold f
    exact ((continuous_id.pow 2).div_const 4).sub
      ((continuous_id.mul Real.continuous_mul_log).div_const 2)
  have hf (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
      HasDerivAt f (-(x*Real.log x)) x := by
    have H := (((hasDerivAt_id x).pow 2).div_const 4).sub
      (((hasDerivAt_id x).mul (Real.hasDerivAt_mul_log hx.1.ne')).div_const 2)
    change HasDerivAt f _ x at H
    convert H using 1
    norm_num [id]
    ring
  have hi : IntervalIntegrable (fun x : ℝ => -(x*Real.log x)) volume 0 1 :=
    Real.continuous_mul_log.neg.intervalIntegrable _ _
  rw [integral_eq_sub_of_hasDerivAt_of_tendsto
    (f:=f) (fa:=f 0) (fb:=f 1) (hint:=hi) (by norm_num) hf
    (tendsto_nhdsWithin_of_tendsto_nhds hc.continuousAt.tendsto)
    (tendsto_nhdsWithin_of_tendsto_nhds hc.continuousAt.tendsto)]
  norm_num [f]

theorem integral_barrier_lower_entropy :
    (∫ x in (0:ℝ)..1, x*(1-Real.log x)) = 3/4 := by
  have H (x : ℝ) : x*(1-Real.log x) = x + (-(x*Real.log x)) := by ring
  simp_rw [H]
  have h0 : IntervalIntegrable (fun x : ℝ => x) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  have h1 : IntervalIntegrable (fun x : ℝ => -(x*Real.log x)) volume 0 1 :=
    Real.continuous_mul_log.neg.intervalIntegrable _ _
  rw [intervalIntegral.integral_add h0 h1, integral_barrier_entropy]
  norm_num

#print axioms integral_barrier_lower_entropy
end OSP.Erdos413
