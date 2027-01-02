import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
open Finset Filter
open scoped Topology
namespace WaterTail
noncomputable section
def z : ℝ := 33/32
lemma constants : 1 < z ∧ (3/4+z^8/4)/z^3 < 1 ∧ (1+z^8)/(2*z^5) < 1 := by
  norm_num [z]
lemma markov (s : Finset ℕ) (p : ℕ → ℝ) (e : ℕ → ℕ) (b k : ℕ) (A : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (hm : ∑ i ∈ s, p i * z ^ e i ≤ A ^ k)
    (u : Finset ℕ) (hu : u ⊆ s) (he : ∀ i ∈ u, b*k ≤ e i) :
    ∑ i ∈ u, p i ≤ (A/z^b)^k := by
  have hz := constants.1
  have hz0 : 0 < z := by linarith
  rw [div_pow, ← pow_mul, le_div_iff₀ (by positivity), sum_mul]
  apply le_trans _ hm
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hu
    (fun i hi _ => mul_nonneg (hp i hi) (pow_nonneg (by linarith : 0 ≤ z) (e i))))
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hz.le (he i hi)) (hp i (hu hi))
lemma choose_start {c ε : ℝ} (hc : 0 ≤ c) (hc' : c < 1) (he : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ c^m/(1-c) < ε := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one hc hc'
  have ht := h.eventually (gt_mem_nhds (mul_pos he (sub_pos.mpr hc')))
  obtain ⟨m,hm,hm'⟩ := ((eventually_gt_atTop 0).and ht).exists
  exact ⟨m,hm,(div_lt_iff₀ (sub_pos.mpr hc')).mpr hm'⟩
lemma tail (c : ℝ) (hc : 0 ≤ c) (hl : c < 1) (m : ℕ)
    (K : ℕ → ℕ) (B : ℕ → ℝ) (hB : B 0 = 0) (hK : K 0 = 0)
    (step : ∀ n, (K (n+1) = K n ∧ B (n+1) ≤ B n) ∨
      (K (n+1) = K n + 1 ∧ B (n+1) ≤ B n + if m ≤ K n+1 then c^(K n+1) else 0)) :
    ∀ n, B n ≤ c^m/(1-c) := by
  have h0 : 0 < 1-c := by linarith
  have aux : ∀ n, B n + c^(max m (K n+1))/(1-c) ≤ c^m/(1-c) := by
    intro n
    induction n with
    | zero =>
      rw [hB,hK,zero_add]
      exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one hc hl.le (le_max_left _ _)) h0.le
    | succ n ih =>
      rcases step n with ⟨h,e⟩|⟨h,e⟩
      · rw [h]
        exact (add_le_add_left e _).trans ih
      · rw [h]
        by_cases hm : m ≤ K n+1
        · rw [if_pos hm] at e
          rw [max_eq_right hm] at ih
          rw [max_eq_right (by omega : m ≤ K n + 1 + 1)]
          have he : c^(K n+1) + c^(K n+1+1)/(1-c) = c^(K n+1)/(1-c) := by
            rw [pow_succ c (K n+1)]
            field_simp
            <;> ring
          linarith
        · rw [if_neg hm, add_zero] at e
          rw [max_eq_left (by omega : K n+1 ≤ m)] at ih
          rw [max_eq_left (by omega : K n+1+1 ≤ m)]
          exact (add_le_add_left e _).trans ih
  intro n
  exact (le_add_of_nonneg_right (div_nonneg (pow_nonneg hc _) h0.le)).trans (aux n)
end
end WaterTail
