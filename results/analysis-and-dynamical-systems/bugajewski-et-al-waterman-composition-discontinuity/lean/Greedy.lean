import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
noncomputable section
namespace WaterGreedy
open Real
def forced (n : ℕ) : Prop := ∃ m : ℕ, 1 ≤ m ∧ n = 2^(m^2)
def T (c : ℝ) (n : ℕ) := c * log ((n:ℝ)+1)
open Classical in
def count (c : ℝ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if forced (n+1) ∨ (count c n:ℝ) < T c (n+1) then count c n + 1 else count c n
lemma steps (c : ℝ) (n : ℕ) :
    (count c (n+1) = count c n ∨ count c (n+1) = count c n+1) ∧
    (forced (n+1) → count c (n+1) = count c n+1) := by
  rw [count]
  split <;> tauto
lemma monoT {c : ℝ} (hc : 0 < c) : Monotone (T c) := by
  intro n m h
  unfold T
  exact mul_le_mul_of_nonneg_left (log_le_log (by positivity)
    (add_le_add_left (Nat.cast_le.mpr h) _)) hc.le
lemma slow {c : ℝ} (hc : 0 < c) (n : ℕ) (hn : c ≤ n) :
    T c (n+1) ≤ T c n + 1 := by
  let x := (n:ℝ)+1
  have hx : 0 < x := by unfold x; positivity
  have he := log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  rw [Real.log_div (by positivity) hx.ne'] at he
  have hh : (x+1)/x - 1 = 1/x := by field_simp; ring
  rw [hh] at he
  have hz : c * (1/x) ≤ 1 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hx]
    unfold x
    linarith
  unfold T
  rw [Nat.cast_succ]
  change c * log (x+1) ≤ c * log x + 1
  linarith [mul_le_mul_of_nonneg_left he hc.le]

lemma separated {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → i < j → forced i → forced j → T c i + 1 ≤ T c j := by
  have lp : 0 < log 2 := Real.log_pos (by norm_num)
  obtain ⟨M,hM⟩ := exists_nat_gt (1/(c*log 2))
  refine ⟨2^(M^2), ?_⟩
  rintro _ _ hn hij ⟨m,hm,rfl⟩ ⟨l,hl,rfl⟩
  have mm : M ≤ m := by
    by_contra! hh
    have hsq : m^2 < M^2 := by nlinarith
    exact (not_lt_of_ge hn) (pow_lt_pow_right₀ (by decide : (1:ℕ)<2) hsq)
  have ml : m < l := by
    by_contra! hh
    exact not_lt_of_ge (pow_le_pow_right₀ (by decide : (1:ℕ)≤2)
      (show l^2 ≤ m^2 by nlinarith)) hij
  have gap : m^2+1+M ≤ l^2 := by nlinarith
  have g : ((m:ℝ)^2+1+M) ≤ (l:ℝ)^2 := by exact_mod_cast gap
  have ge : 1 < (M:ℝ)*(c*log 2) := (div_lt_iff₀ (by positivity)).mp hM
  unfold T
  push_cast
  have a : log ((2:ℝ)^(m^2)+1) ≤ log ((2:ℝ)^(m^2+1)) := by
    apply log_le_log (by positivity)
    rw [pow_succ (2:ℝ) (m^2)]
    have hp : (1:ℝ) ≤ 2^(m^2) := one_le_pow₀ (by norm_num)
    linarith
  have b : log ((2:ℝ)^(l^2)) ≤ log ((2:ℝ)^(l^2)+1) :=
    log_le_log (by positivity) (by linarith)
  rw [Real.log_pow 2 (m^2+1)] at a
  rw [Real.log_pow 2 (l^2)] at b
  push_cast at a b
  linarith [mul_le_mul_of_nonneg_left a hc.le, mul_le_mul_of_nonneg_left b hc.le,
    mul_le_mul_of_nonneg_right g (show 0 ≤ c * log 2 by positivity)]

lemma bounded {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, |(count c n:ℝ) - T c n| ≤ C := by
  obtain ⟨L,hL⟩ := separated hc
  obtain ⟨M,hM⟩ := exists_nat_gt c
  let N := max L M
  let C := (count c N:ℝ) + T c N + 2
  have t0 (n : ℕ) : 0 ≤ T c n :=
    mul_nonneg hc.le (log_nonneg (by simp))
  have hC : 2 ≤ C := by unfold C; linarith [t0 N,Nat.cast_nonneg (α := ℝ) (count c N)]
  have mc : Monotone (count c) := monotone_nat_of_le_succ fun n => by
    rcases (steps c n).1 with e|e <;> omega
  have mt := monoT hc
  have aux : ∀ n : ℕ, N ≤ n →
      (T c n ≤ (count c n:ℝ)+C) ∧ ((count c n:ℝ) ≤ T c n+C) ∧
      ∀ j, n < j → forced j → (count c n:ℝ)+1 ≤ T c j+C := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      unfold C
      have z := Nat.cast_nonneg (α := ℝ) (count c N)
      refine ⟨by linarith [t0 N], by linarith [t0 N], ?_⟩
      intro j _ _
      linarith [t0 N,t0 j]
    | succ n hn ih =>
      have hs := slow hc n (hM.le.trans (Nat.cast_le.mpr ((le_max_right L M).trans hn)))
      have mm := mt (Nat.le_succ n)
      rw [count]
      split
      ·   rename_i h
          push_cast
          refine ⟨by linarith [ih.1], ?_, ?_⟩
          · rcases h with hf|ht
            · exact ih.2.2 _ (Nat.lt_succ_self n) hf
            · linarith
          · intro j hj fj
            rcases h with hf|ht
            · have sep := hL (n+1) j ((le_max_left L M).trans (hn.trans (Nat.le_succ n))) hj hf fj
              linarith [ih.2.2 _ (Nat.lt_succ_self n) hf]
            · linarith [mt hj.le]
      ·   rename_i h
          refine ⟨by linarith [le_of_not_gt (not_or.mp h).2], by linarith [ih.2.1], ?_⟩
          intro j hj fj
          exact ih.2.2 j (by omega) fj
  refine ⟨C, by linarith, fun n => abs_le.mpr ?_⟩
  rcases le_total N n with hn|hn
  · exact ⟨by linarith [(aux n hn).1], by linarith [(aux n hn).2.1]⟩
  · have v : (count c n:ℝ) ≤ count c N := Nat.cast_le.mpr (mc hn)
    unfold C
    constructor <;> linarith [t0 N,t0 n,mt hn,Nat.cast_nonneg (α := ℝ) (count c n)]
end WaterGreedy
