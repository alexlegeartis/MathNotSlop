import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
open Real
namespace AreaScale
lemma chooseL (p δ : ℝ) (hp : 7 ≤ p) (hd : 0 < δ) :
    ∃ L : ℕ, 1 ≤ L ∧ (p-1)^2/(p*p*L) < δ/3 := by
  obtain ⟨L,h⟩ := exists_nat_gt (max 1 (3*(p-1)^2/(δ*p*p)))
  have hl := lt_of_le_of_lt (le_max_left _ _) h
  have hL : (1:ℝ) ≤ L := hl.le
  have ha := (div_lt_iff₀ (show 0 < δ*p*p by positivity)).mp (lt_of_le_of_lt (le_max_right _ _) h)
  exact ⟨L, by exact_mod_cast hL, (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

lemma errB (p L r : ℝ) (hp : 7 ≤ p) (hl : 1 ≤ L) (hr : 1 ≤ r) :
    (p-1)^2*r/(p*(p*(L*r+1)-1)) ≤ (p-1)^2/(p*p*L) := by
  have ht : 0 < p*(L*r+1)-1 := by nlinarith [show 0 < p*(L*r) by positivity]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hsub : 0 < p-1 := by linarith
  have hpos : 0 ≤ (p-1)^2*p*(p-1) := by positivity
  linarith only [hpos]

lemma radiusB (p L : ℝ) (s : ℕ) (hp : 7 ≤ p) (hl : 1 ≤ L) (hs : 1 ≤ s) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, 0 < m →
    (p*(L*(s:ℝ)^m+1))^(s^m) + 4 ≤ exp (C*m*(s:ℝ)^m) := by
  let K := 5*p*(L+1)
  have hk : 1 ≤ K := by unfold K; nlinarith
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have lk := Real.log_nonneg hk
  have ls := Real.log_nonneg hs'
  refine ⟨1+log K+log s, by linarith, fun m hm => ?_⟩
  have hr := one_le_pow₀ hs' (n:=m)
  have hn : 1 ≤ s^m := one_le_pow₀ hs
  have hb : 1 ≤ p*(L*(s:ℝ)^m+1) := by nlinarith [show 0 ≤ p*(L*(s:ℝ)^m) by positivity]
  have hu : 5*(p*(L*(s:ℝ)^m+1)) ≤ K*(s:ℝ)^m := by unfold K; nlinarith
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  calc
    _ ≤ 5*(p*(L*(s:ℝ)^m+1))^(s^m) := by linarith [one_le_pow₀ hb (n:=s^m)]
    _ ≤ (5*(p*(L*(s:ℝ)^m+1)))^(s^m) := by
      rw [mul_pow (5:ℝ) (p*(L*(s:ℝ)^m+1)) (s^m)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5) hn
    _ ≤ (K*(s:ℝ)^m)^(s^m) := pow_le_pow_left₀ (by positivity) hu _
    _ ≤ _ := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp, Nat.cast_pow, mul_comm ((s:ℝ)^m)]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
end AreaScale
