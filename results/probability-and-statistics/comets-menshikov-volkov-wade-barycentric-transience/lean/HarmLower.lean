import Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Finset Real
namespace CMVW
lemma sum_lower (n : ℕ) :
    log ((n:ℝ)+800) - log 800 ≤ ∑ i ∈ range n, 1/((i:ℝ)+800) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have a : 0 < (n:ℝ)+800 := by positivity
    have b : 0 < (n:ℝ)+1+800 := by positivity
    have e := Real.log_le_sub_one_of_pos (div_pos b a)
    rw [Real.log_div b.ne' a.ne',show ((n:ℝ)+1+800)/((n:ℝ)+800)-1 =
          1/((n:ℝ)+800) by field_simp; ring] at e
    linarith
lemma final_log {x y g b : ℝ} {n : ℕ}
    (hx : x = g + y) (hy : 200 - 96*log ((n:ℝ)+801) ≤ y)
    (hg : 166*(∑ i ∈ range n, 1/((i:ℝ)+800)) - b ≤ g) :
    70*log ((n:ℝ)+801) - (b + 166*log 800) ≤ x := by
  have a : 0 < (n:ℝ)+800 := by positivity
  have c : 0 < (n:ℝ)+801 := by positivity
  have e := Real.log_le_sub_one_of_pos (div_pos c a)
  rw [Real.log_div c.ne' a.ne'] at e
  have h : ((n:ℝ)+801)/((n:ℝ)+800) ≤ 2 := by
    rw [div_le_iff₀ a]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  linarith [sum_lower n]
end CMVW
