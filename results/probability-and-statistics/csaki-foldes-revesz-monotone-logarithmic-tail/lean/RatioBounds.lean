import Blocks
open Filter Topology
namespace Blocks
lemma m_lower : ∀ᶠ j : ℕ in atTop, (n j:ℝ)/(2*(j:ℝ)^4) ≤ (m j:ℝ) := by
  filter_upwards [eventually_gt_atTop 1] with j hj
  have hm : 1 ≤ m j := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    exact (Nat.zero_le _).trans_lt (gap (by omega : 0 < k))
  have h : n j < (m j+1)*j^4 := by
    by_contra! h
    have H : m j+1 ≤ m j := (Nat.le_div_iff_mul_le (by positivity : 0<j^4)).mpr h
    omega
  apply (div_le_iff₀ (by positivity)).mpr
  exact_mod_cast (show n j ≤ m j*(2*j^4) by
    rw [←mul_assoc]; exact h.le.trans (Nat.mul_le_mul_right _ (by omega)))
lemma sum_pair :
    Summable (fun j : ℕ => (1+Real.log (2*((j:ℝ)+1)^4))/Real.log (n (j+1))) ∧
    Summable (fun j : ℕ => 1/Real.log (n (j+1))) := by
  have hd : ∀ᶠ j : ℕ in atTop, 0 < Real.log (n (j+1)) ∧
      0 ≤ Real.log (2*((j:ℝ)+1)^4) ∧
      1+Real.log (2*((j:ℝ)+1)^4) ≤ 7*Real.log (n j) := by
    filter_upwards [eventually_gt_atTop 0] with j hj
    have H : j+1 ≤ n j := (show j<2^j from Nat.lt_pow_self (by decide)).trans_le (grows hj)
    have hp : (1:ℝ)<n (j+1) := by
      exact_mod_cast (show 1<n (j+1) by have Hn : n j < n (j+1) := n_strict (Nat.lt_succ_self j); omega)
    have hj' : (j:ℝ)+1 ≤ n j := by exact_mod_cast H
    have hn : (2:ℝ)≤n j := by exact_mod_cast (show 2≤n j by omega)
    have hl := Real.log_le_log (by norm_num) hn
    have hb := Real.log_le_log (by positivity) hj'
    have hc := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
    rw [Real.log_inv] at hc
    norm_num at hc
    refine ⟨Real.log_pos hp,Real.log_nonneg ?_,?_⟩
    · have hg := one_le_pow₀ (show (1:ℝ)≤(j:ℝ)+1 by simp) (n:=4)
      linarith
    · rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast; linarith
  rw [←Nat.cofinite_eq_atTop] at hd
  constructor
  · apply Summable.of_norm_bounded_eventually (log_ratio.mul_left 7)
    filter_upwards [hd] with j h
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (by linarith [h.2.1]) h.1.le),←mul_div_assoc]
    exact div_le_div_of_nonneg_right h.2.2 h.1.le
  · apply Summable.of_norm_bounded_eventually (log_ratio.mul_left 7)
    filter_upwards [hd] with j h
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg zero_le_one h.1.le),←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [h.2.1,h.2.2]) h.1.le
end Blocks
