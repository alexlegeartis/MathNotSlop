import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic
open Filter
theorem dyadic_time_rate (E : ℕ → ℝ) (h : Antitone E) {C : ℝ} (hc : 0 ≤ C)
    (bound : ∀ᶠ j : ℕ in atTop, E (2^j) ≤ C * (j:ℝ)^2 / (2:ℝ)^j) :
    ∀ᶠ n : ℕ in atTop, E n ≤ (2*C / Real.log 2 ^ 2) * Real.log (n+2) ^ 2 / n := by
  obtain ⟨J,hJ⟩ := eventually_atTop.1 bound
  refine eventually_atTop.2 ⟨2^J, fun n hn => ?_⟩
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  let j := Nat.log 2 n
  have hj : J ≤ j := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hn0.ne').2 hn
  have lo : 2^j ≤ n := Nat.pow_log_le_self 2 hn0.ne'
  have hi : n < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hi' : (n:ℝ) ≤ 2^j * 2 := by rw [pow_succ] at hi; exact_mod_cast hi.le
  have lo' : (2:ℝ)^j ≤ (n:ℝ)+2 := by
    have hh : (2:ℝ)^j ≤ n := by exact_mod_cast lo
    linarith
  have hl := Real.log_le_log (by positivity) lo'
  rw [Real.log_pow] at hl
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hs := pow_le_pow_left₀ (by positivity) hl 2
  refine (h lo).trans ((hJ j hj).trans ?_)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ C * (j:ℝ)^2 * (2^j * 2) := mul_le_mul_of_nonneg_left hi' (by positivity)
    _ = (2*C / Real.log 2 ^ 2) * ((j:ℝ)*Real.log 2)^2 * 2^j := by field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)
