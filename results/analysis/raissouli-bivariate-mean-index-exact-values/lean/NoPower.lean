import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
namespace MeanAux
theorem no_power (q : ℝ) :
    ¬ ∀ z : ℝ, 1 < z → Real.log z = q * Real.log ((z+1)/2) := by
  intro h
  have h3 := h 3 (by norm_num)
  have h7 := h 7 (by norm_num)
  rw [show ((3:ℝ)+1)/2 = 2 by norm_num] at h3
  rw [show ((7:ℝ)+1)/2 = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at h7
  have he : Real.log 7 = Real.log (3*3) := by
    rw [Real.log_mul (by norm_num) (by norm_num)]
    linarith
  exact (Real.log_lt_log (by norm_num : (0:ℝ) < 7) (by norm_num : (7:ℝ) < 3*3)).ne he
end MeanAux
