import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
open Real
lemma chernoffSign {s u : ℝ} (hs : 0 < s)
    (hu : (s < 1 ∧ u < s) ∨ (1 < s ∧ s < u)) :
    s - 1 - u * log s < 0 := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv] at h
  have h' := mul_le_mul_of_nonneg_right h hs.le
  rw [sub_mul,inv_mul_cancel₀ hs.ne',one_mul] at h'
  have hl : s * log s < u * log s := by
    rcases hu with ⟨hl,hu⟩ | ⟨hl,hu⟩
    · exact mul_lt_mul_of_neg_right hu (Real.log_neg hs hl)
    · exact mul_lt_mul_of_pos_right hu (Real.log_pos hl)
  linarith
