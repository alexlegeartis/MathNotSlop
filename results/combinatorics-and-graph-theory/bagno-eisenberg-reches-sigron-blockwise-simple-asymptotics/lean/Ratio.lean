import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
namespace Blockwise
open Finset
lemma factor_ratio_desc (n r : ℕ) (h : r ≤ n) :
    ((n-r).factorial:ℝ)/(n.factorial:ℝ) = 1/(n.descFactorial r:ℝ) := by
  have ha : ((n-r).factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have he : (n.factorial:ℝ) = ((n-r).factorial:ℝ)*(n.descFactorial r:ℝ) := by
    exact_mod_cast (Nat.factorial_mul_descFactorial h).symm
  rw [he, div_mul_eq_div_div,div_self ha]
lemma factor_ratio_eq (n r : ℕ) (h : r ≤ n) :
    ((n-r).factorial:ℝ)/(n.factorial:ℝ) = 1/(∏ i ∈ range r, ((n-i:ℕ):ℝ)) := by
  rw [factor_ratio_desc n r h,Nat.descFactorial_eq_prod_range,Nat.cast_prod]
lemma factor_ratio_bound (n r : ℕ) (hn : 24 ≤ n) (hr : r ≤ 12) :
    ((n-r).factorial:ℝ)/(n.factorial:ℝ) ≤ (2/(n:ℝ))^r := by
  rw [factor_ratio_desc n r (by omega)]
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have h : (n:ℝ)/2 ≤ ((n+1-r:ℕ):ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact_mod_cast (show n ≤ (n+1-r)*2 by omega)
  have h' : ((n:ℝ)/2)^r ≤ (n.descFactorial r:ℝ) :=
    (pow_le_pow_left₀ (by positivity) h r).trans (by exact_mod_cast Nat.pow_sub_le_descFactorial n r)
  exact (one_div_le_one_div_of_le (by positivity) h').trans_eq (by rw [one_div,←inv_pow,inv_div])
end Blockwise
