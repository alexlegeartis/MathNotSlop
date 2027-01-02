import Parameters
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
open Set MeasureTheory
namespace AV
lemma core_exact (j : ℕ) :
    (∫ t in Icc (θ j-δ j) (θ j+δ j), δ j/(ε j+|t-θ j|)) =
      2*δ j*Real.log (1+δ j/ε j) := by
  have ep := ε_pos j
  have dp := δ_pos j
  let f := fun t : ℝ => δ j/(ε j+|t-θ j|)
  let g := fun t : ℝ => δ j/(ε j+t)
  have cf : Continuous f := by
    unfold f
    exact continuous_const.div (by fun_prop) (fun t => by positivity)
  have l : θ j-δ j ≤ θ j := by linarith
  have r : θ j ≤ θ j+δ j := by linarith
  have e1 : EqOn f (fun t => g (θ j-t)) (uIcc (θ j-δ j) (θ j)) := by
    rw [uIcc_of_le l]
    intro t ht
    dsimp [f,g]
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have e2 : EqOn f (fun t => g (t-θ j)) (uIcc (θ j) (θ j+δ j)) := by
    rw [uIcc_of_le r]
    intro t ht
    dsimp [f,g]
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
  have val : (∫ t in (0:ℝ)..δ j, g t) = δ j * Real.log (1+δ j/ε j) := by
    have hs := intervalIntegral.integral_comp_add_left (a := 0) (b := δ j)
      (fun x : ℝ => 1/x) (ε j)
    rw [add_zero,integral_one_div_of_pos ep (add_pos ep dp),add_div,div_self ep.ne'] at hs
    rw [show g = fun x : ℝ => δ j * (1/(ε j+x)) by funext x; simp [g,div_eq_mul_inv],
      intervalIntegral.integral_const_mul,hs]
  change (∫ t in Icc (θ j-δ j) (θ j+δ j), f t) = _
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (l.trans r),
    ← intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable _ (θ j))
      (cf.intervalIntegrable _ _),
    intervalIntegral.integral_congr e1,intervalIntegral.integral_congr e2,
    intervalIntegral.integral_comp_sub_left g,intervalIntegral.integral_comp_sub_right g,
    sub_self,sub_sub_cancel,add_sub_cancel_left,val]
  ring
lemma core_lower (j : ℕ) :
    2*δ j*n j ≤ ∫ t in Icc (θ j-δ j) (θ j+δ j), δ j/(ε j+|t-θ j|) := by
  rw [core_exact,← log_ratio j]
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (div_pos (δ_pos j) (ε_pos j)) (by linarith))
    (mul_nonneg (by norm_num) (δ_pos j).le)
end AV
