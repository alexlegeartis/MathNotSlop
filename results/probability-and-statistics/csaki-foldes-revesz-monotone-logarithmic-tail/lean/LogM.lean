import Blocks
open Filter Topology
namespace Blocks
lemma m_ratio : Tendsto (fun j => Real.log (m j)/Real.log (n j)) atTop (𝓝 1) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have ht : Tendsto (fun j : ℕ => 1 - 5 * (Real.log (n j)/Real.log (n (j+1)))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (log_ratio.tendsto_atTop_zero.const_mul 5)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0,m_gap] with j hj hgap
    have H : j+1 ≤ n j := (show j<2^j from Nat.lt_pow_self (by decide)).trans_le (grows hj)
    have hn : 2 ≤ n j := by omega
    have hp : 1 < n (j+1) := by have Hn : n j < n (j+1) := n_strict (Nat.lt_succ_self j); omega
    have hm : 1 ≤ m (j+1) := by omega
    have bd : n (j+1) ≤ m (j+1) * n j ^ 5 := by
      have b : n (j+1) < (m (j+1)+1)*(j+1)^4 := by
        by_contra! h
        have := (Nat.le_div_iff_mul_le (by positivity : 0 < (j+1)^4)).mpr h
        change m (j+1)+1 ≤ m (j+1) at this
        omega
      have u : m (j+1)+1 ≤ m (j+1)*n j := by nlinarith
      exact b.le.trans ((Nat.mul_le_mul u (Nat.pow_le_pow_left H 4)).trans (by ring_nf <;> exact le_rfl))
    have hr : (1:ℝ)<n (j+1) := by exact_mod_cast hp
    have a := Real.log_le_log (zero_lt_one.trans hr)
      (show (n (j+1):ℝ) ≤ (m (j+1):ℝ) * (n j:ℝ)^5 by exact_mod_cast bd)
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at a
    push_cast at a
    have hlog := Real.log_pos hr
    change 1 - 5 * (Real.log (n j)/Real.log (n (j+1))) ≤ Real.log (m (j+1))/Real.log (n (j+1))
    rw [←mul_div_assoc,sub_le_iff_le_add,←add_div,le_div_iff₀ hlog,one_mul]
    linarith
  · filter_upwards [eventually_gt_atTop 0,m_gap] with j hj hgap
    have H := grows hj
    have h1 : 0 < n j := lt_of_lt_of_le (by positivity) H
    have hm : 0 < m (j+1) := by omega
    have hn : (1:ℝ) < n (j+1) := by
      exact_mod_cast (show 1 < n (j+1) by have Hn : n j < n (j+1) := n_strict (Nat.lt_succ_self j); omega)
    apply (div_le_one (Real.log_pos hn)).mpr
    exact Real.log_le_log (by positivity) (by exact_mod_cast (show m (j+1) ≤ n (j+1) from Nat.div_le_self _ _))
end Blocks
