import Basics
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Blockwise
lemma wc_error (I : RootInput) (n : ℕ) (hn : 4 ≤ n) (x a b : ℝ)
    (hs : |(sc n:ℝ)/n.factorial - x| ≤ a)
    (hr : (rc n:ℝ)/n.factorial ≤ b) :
    |(wc n:ℝ)/n.factorial - x| ≤ a + b := by
  have h : (rc n:ℝ) = (wc n:ℝ) - sc n := by
    rw [rc_eq I hn,Nat.cast_sub (sc_le_wc I hn)]
  have he : (wc n:ℝ)/n.factorial - x =
      (sc n:ℝ)/n.factorial - x + (rc n:ℝ)/n.factorial := by
    rw [h,sub_div]; ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add hs ?_)
  rwa [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
end Blockwise
