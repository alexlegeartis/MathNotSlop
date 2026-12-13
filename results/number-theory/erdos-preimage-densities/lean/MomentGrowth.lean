import MomentLocalBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.IntervalCases

open scoped BigOperators
namespace ErdosMultiplicity

theorem pow4_le_const_two_pow (e : ℕ) : (e:ℝ)^4 ≤ 256*(2:ℝ)^e := by
  induction e using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num
  | more n h0 h1 =>
    by_cases hn : 6≤n
    · have hnr : (6:ℝ)≤n := by exact_mod_cast hn
      have hN : (n:ℝ)+2≤(4/3:ℝ)*n := by linarith
      have H := pow_le_pow_left₀ (by positivity : 0≤(n:ℝ)+2) hN 4
      have he : (0:ℝ)≤(n:ℝ)^4 := by positivity
      have hc : ((4/3:ℝ)*(n:ℝ))^4≤4*(n:ℝ)^4 := by rw [mul_pow]; nlinarith
      have hp := mul_le_mul_of_nonneg_left h0 (by norm_num : (0:ℝ)≤4)
      push_cast
      rw [pow_add]
      norm_num
      linarith
    · interval_cases n <;> norm_num

theorem pow4_le_sixteen_pow (e : ℕ) : (e:ℝ)^4 ≤ 16^e := by
  have H (e : ℕ) : (e:ℝ)≤2^e := by
    induction e with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ,pow_succ]
      have h1 : (1:ℝ)≤(2:ℝ)^n := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
      linarith
  calc
    _ ≤ ((2:ℝ)^e)^4 := pow_le_pow_left₀ (by positivity) (H e) 4
    _ = _ := by rw [←pow_mul,mul_comm,pow_mul]; norm_num

theorem small_weight_sq_bound (p e : ℕ) (hp : 2≤p) (he : 1≤e) :
    (((e:ℝ)^2) * (1+12/(p:ℝ)))^2 ≤ 112^2*(p:ℝ)^e := by
  have hp' : (2:ℝ)≤p := by exact_mod_cast hp
  have hpos : (0:ℝ)<p := by linarith
  have hf : 1+(12:ℝ)/p≤7 := by
    have := (div_le_iff₀ hpos).2 (show (12:ℝ)≤6*p by linarith)
    linarith
  have Hp := pow_le_pow_left₀ (by positivity : (0:ℝ)≤2) hp' e
  have hsq := pow_le_pow_left₀ (by positivity : 0≤1+(12:ℝ)/p) hf 2
  calc
    _ = (e:ℝ)^4 * (1+12/(p:ℝ))^2 := by ring
    _ ≤ (256*(2:ℝ)^e)*7^2 := mul_le_mul (pow4_le_const_two_pow e) hsq (by positivity) (by positivity)
    _ ≤ _ := by nlinarith

theorem large_weight_sq_bound (p e : ℕ) (hp : 64≤p) (he : 1≤e) :
    (((e:ℝ)^2) * (1+12/(p:ℝ)))^2 ≤ (p:ℝ)^e := by
  have hp' : (64:ℝ)≤p := by exact_mod_cast hp
  have hpos : (0:ℝ)<p := by linarith
  have hf : 1+(12:ℝ)/p≤2 := by
    have := (div_le_iff₀ hpos).2 (show (12:ℝ)≤1*p by linarith)
    linarith
  have Hp := pow_le_pow_left₀ (by positivity : (0:ℝ)≤64) hp' e
  have hsq := pow_le_pow_left₀ (by positivity : 0≤1+(12:ℝ)/p) hf 2
  have h4 : (4:ℝ)≤(4:ℝ)^e := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤4) he
  calc
    _ = (e:ℝ)^4 * (1+12/(p:ℝ))^2 := by ring
    _ ≤ (16:ℝ)^e*2^2 := mul_le_mul (pow4_le_sixteen_pow e) hsq (by positivity) (by positivity)
    _ ≤ (16:ℝ)^e*4^e := mul_le_mul_of_nonneg_left (by norm_num at h4 ⊢; exact h4) (by positivity)
    _ = (64:ℝ)^e := by rw [←mul_pow]; norm_num
    _ ≤ _ := Hp

#print axioms small_weight_sq_bound
#print axioms large_weight_sq_bound
end ErdosMultiplicity
