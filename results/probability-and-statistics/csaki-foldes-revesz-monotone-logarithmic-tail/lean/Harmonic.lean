import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
open Finset
namespace CFR
lemma harmonicTail (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ i ∈ Ico m n, 1/((i:ℝ)+1) ≤ Real.log n - Real.log m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have ha := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/(n+1) by positivity)
    rw [Real.log_div hp.ne' (by positivity)] at ha
    have he : (n:ℝ)/(n+1) + 1/(n+1) = 1 := by rw [←add_div, div_self (by positivity)]
    rw [sum_Ico_succ_top hn,Nat.cast_succ]
    linarith
lemma harmonicBound (n : ℕ) :
    ∑ i ∈ range n, 1/((i:ℝ)+1) ≤ 1+Real.log n := by
  by_cases h : n=0
  · subst n; simp
  have hn : 1≤n := by omega
  have ht := harmonicTail 1 n le_rfl hn
  rw [Nat.cast_one,Real.log_one, sub_zero] at ht
  rw [← Nat.Ico_zero_eq_range, ←sum_Ico_consecutive _ (by decide : 0≤1) hn]
  simpa using add_le_add_right ht (1:ℝ)
end CFR
