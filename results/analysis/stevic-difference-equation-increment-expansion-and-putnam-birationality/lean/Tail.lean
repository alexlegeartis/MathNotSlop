import Weights
open Filter Set Topology Asymptotics
namespace Stevic
lemma tail_by_barrier {p q : ℕ} (hq : 0 < q) {e : ℕ → ℝ}
    (h : Big p (q+1) (fun n => e (n+1)-e n))
    (bar : ∀ᶠ n in atTop, W p (q+1) n ≤ 4*(W p q n-W p q (n+1))) :
    ∃ c : ℝ, Tendsto e atTop (𝓝 c) ∧ Big p q (fun n => e n-c) := by
  obtain ⟨C,hC,hb⟩ := h.bound
  let B := fun n => 4*C*W p q n
  have bt : Tendsto B atTop (𝓝 0) := by
    simpa [B] using (W_tendsto p q hq).const_mul (4*C)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hb.and bar).and (W_pos p q))
  have bn (n) (hn : N ≤ n) : 0 ≤ B n :=
    mul_nonneg (by positivity) (hN n hn).2.le
  have bound (n) (hn : N ≤ n) (m) (hm : n ≤ m) : dist (e m) (e n) ≤ B n - B m := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      obtain ⟨u,v⟩ := (hN k (hn.trans hk)).1
      have step : dist (e (k+1)) (e k) ≤ B k-B (k+1) := by
        rw [Real.dist_eq]
        exact u.trans (by unfold B; linarith [mul_le_mul_of_nonneg_left v hC.le])
      exact (dist_triangle _ (e k) _).trans (by linarith)
  have hc : CauchySeq e := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop N).and (bt.eventually (gt_mem_nhds hε))).exists
    exact ⟨n,fun m hm => (bound n hn m hm).trans_lt
      ((sub_le_self _ (bn m (hn.trans hm))).trans_lt he)⟩
  obtain ⟨c,tc⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨c,tc,Big.of_bound (4*C) ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [← Real.dist_eq, dist_comm]
  exact le_of_tendsto (tc.dist (tendsto_const_nhds (x:=e n))) (by
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (bound n hn m hm).trans (sub_le_self _ (bn m (hn.trans hm))))

lemma log_bar : ∀ᶠ n in atTop, W 1 2 n ≤ 4*(W 1 1 n-W 1 1 (n+1)) := by
  filter_upwards [log_nat_top.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop (1:ℕ)] with n hl hn
  have x : (1:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
  rw [Real.log_div (by positivity) p.ne'] at h
  have hh : (n:ℝ)*(Real.log (n+1:ℝ)-Real.log n) ≤ 1 := by
    have e := mul_le_mul_of_nonneg_left h p.le
    have he : (n:ℝ)*(((n:ℝ)+1)/n-1)=1 := by field_simp [p.ne']; ring
    rw [he] at e; exact e
  unfold W
  push_cast
  simp only [pow_one]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hh p.le, mul_nonneg (sub_nonneg.mpr x)
    (show 0 ≤ Real.log (n:ℝ) by linarith),mul_le_mul_of_nonneg_left hl p.le]

lemma log2_bar : ∀ᶠ n in atTop, W 2 3 n ≤ 4*(W 2 2 n-W 2 2 (n+1)) := by
  filter_upwards [log_bar,W_pos 1 1,W_pos 1 2,
    (tendsto_add_atTop_nat 1).eventually (W_pos 1 1)] with n h hn hp hs
  have d : 0 ≤ W 1 1 n - W 1 1 (n+1) := by linarith
  have e (k) : W 2 2 k = (W 1 1 k)^2 := by simp [W,div_pow]
  rw [e,e,show W 2 3 n = W 1 2 n * W 1 1 n by unfold W; simp only [pow_one,div_eq_mul_inv]; ring]
  nlinarith [mul_le_mul_of_nonneg_right h hn.le,mul_nonneg d hs.le]
end Stevic
