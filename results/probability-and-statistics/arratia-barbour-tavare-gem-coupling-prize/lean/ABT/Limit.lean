import ABT.Conclusion
import ABT.Comparison

/-! Removing the initial dependence on the 2006 asymptotic theorem. -/
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace ABT

lemma absolute_estimate (t : ℕ) {M : ℕ} (hM : 2 / rate t < M) {n : ℕ} (hn : 0 < n) :
    |D false n 0 - qbar * Real.log n| ≤
    (2*(M:ℝ) + 4*(t:ℝ) + qbar * (H M + 1) + 4*rate t) + 4*rate t * Real.log n := by
  have h := compare t hM n (x := 0) le_rfl
  have a : H n ≤ 1 + Real.log n := harmonic_le_one_add_log _
  have b := log_le_H hn
  have c := mul_le_mul_of_nonneg_left a (rate_pos t).le
  have d := mul_le_mul_of_nonneg_left a qbar_nn
  have e := mul_le_mul_of_nonneg_left b qbar_nn
  obtain ⟨f,g⟩ := bias_bounds t (x := 0) le_rfl
  unfold target margin at h
  rw [abs_le] at h ⊢
  constructor <;> linarith [qbar_nn,Nat.cast_nonneg (α := ℝ) t]

/-- ABT (5.6) in the form of the displayed limit on p. 4. -/
theorem natural_limit : ABT51 := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨t,ht⟩ := exists_pow_lt_of_lt_one (show 0 < ε/16 by positivity)
    (show (1/2:ℝ) < 1 by norm_num)
  have hr : 4*rate t < ε/2 := by unfold rate; linarith
  obtain ⟨M,hM⟩ := exists_nat_gt (2 / rate t)
  let K := 2*(M:ℝ) + 4*(t:ℝ) + qbar * (H M + 1) + 4*rate t
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (1:ℕ),hl.eventually (eventually_gt_atTop (K / (ε/2)))]
    with n hn hk
  have hp := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  change K / (ε/2) < Real.log n at hk
  rw [div_lt_iff₀ (by positivity)] at hk
  rw [Real.dist_eq,ratio,distance_eq, div_sub' hp.ne',mul_comm (Real.log n) qbar,abs_div,abs_of_pos hp,
    div_lt_iff₀ hp]
  have hm := absolute_estimate t hM (show 0 < n by omega)
  change |D false n 0 - qbar * Real.log n| ≤ K + _ at hm
  linarith [mul_lt_mul_of_pos_right hr hp]

end ABT
