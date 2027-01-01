import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
open Real Finset
namespace ShiftCoord
lemma six_sum (k : ℕ) : (∑ l ∈ range (k+1), (6:ℝ)^l) ≤ 6^(k+1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ, pow_succ 6 (k+1)]
    linarith [show (0:ℝ) ≤ 6^(k+1) by positivity]

theorem choose_size (m : ℕ) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    ∃ k : ℕ, 3*(m+1) ≤ k ∧
      B + A*(∑ l ∈ range (k+1), (6:ℝ)^l) ≤ exp (3*((m:ℝ)+1+k)) ∧
      A*((1:ℝ)/2^18)^(k+1)/(1-1/2^18) ≤ exp (-8*((m:ℝ)+1+k)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*A+B)
  let k := n + 3*(m+1)
  have hk : 3*(m+1) ≤ k := by unfold k; omega
  have hr : 3*((m:ℝ)+1) ≤ k := by exact_mod_cast hk
  have hnk : (n:ℝ) ≤ k := by exact_mod_cast (show n ≤ k by unfold k; omega)
  have he : 2*A+B ≤ exp k := by linarith [add_one_le_exp (k:ℝ)]
  have hs : (6:ℝ) ≤ exp 2 := by
    have e : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    rw [e]; nlinarith [exp_one_gt_d9]
  have ht : (1:ℝ)/2^18 ≤ exp (-12) := by
    rw [exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (exp_pos _)
    have e : exp 12 = exp 1 ^ 12 := by
      simpa using exp_nat_mul 1 12
    rw [e]
    calc
      _ ≤ ((11:ℝ)/4)^12 := pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
      _ ≤ _ := by norm_num
  refine ⟨k,hk,?_,?_⟩
  · have h6 : (1:ℝ) ≤ 6^(k+1) := one_le_pow₀ (by norm_num)
    calc
      _ ≤ (2*A+B)*6^(k+1) := by
        nlinarith [mul_le_mul_of_nonneg_left (six_sum k) ha,
          mul_le_mul_of_nonneg_left h6 hb, mul_nonneg ha (zero_le_one.trans h6)]
      _ ≤ exp k * exp 2 ^ (k+1) :=
        mul_le_mul he (pow_le_pow_left₀ (by norm_num) hs _) (by positivity) (exp_pos _).le
      _ ≤ _ := by
        rw [← exp_nat_mul, ← exp_add, exp_le_exp]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) m]
  · have hd : A/(1-1/2^18) ≤ exp k := by
      apply le_trans _ he
      norm_num
      <;> linarith
    calc
      _ = A/(1-1/2^18) * ((1:ℝ)/2^18)^(k+1) := by ring
      _ ≤ exp k * exp (-12) ^ (k+1) :=
        mul_le_mul hd (pow_le_pow_left₀ (by norm_num) ht _) (by positivity) (exp_pos _).le
      _ ≤ _ := by
        rw [← exp_nat_mul, ← exp_add, exp_le_exp]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) m]
end ShiftCoord
