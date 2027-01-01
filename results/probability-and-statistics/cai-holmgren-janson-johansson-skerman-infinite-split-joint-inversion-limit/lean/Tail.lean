import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
open Filter
open scoped Topology
namespace SplitLimit
theorem tail_contract (d : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n)
    (M : ℝ) (hb : ∀ n, d n ≤ M) (κ : ℝ) (hk : κ < 1)
    (step : ∀ K : ℕ, ∀ b : ℝ, 0 < b → (∀ j ≥ K, d j ≤ b) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, d n ≤ κ*b + ε) :
    Tendsto d atTop (𝓝 0) := by
  let r := (max κ 0 + 1)/2
  have hr : 0 < r := by unfold r; linarith [le_max_right κ (0 : ℝ)]
  have hs : κ < r := by unfold r; linarith [le_max_left κ (0 : ℝ)]
  have ht : r < 1 := by unfold r; linarith [max_lt hk (zero_lt_one : (0 : ℝ) < 1)]
  have hm : 0 < M+1 := by linarith [hd 0,hb 0]
  have aux : ∀ m : ℕ, ∀ᶠ n in atTop, d n ≤ r^m * (M+1) := by
    intro m
    induction m with
    | zero =>
      filter_upwards with n
      simp only [pow_zero, one_mul]
      linarith [hb n]
    | succ m ih =>
      obtain ⟨K,hK⟩ := eventually_atTop.1 ih
      have hp := mul_pos (pow_pos hr m) hm
      filter_upwards [step K _ hp hK _ (mul_pos (sub_pos.mpr hs) hp)] with n hn
      rw [pow_succ]
      linarith
  have hlim : Tendsto (fun m : ℕ => r^m * (M+1)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le ht).mul_const (M+1)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨m,hm'⟩ := (hlim.eventually (gt_mem_nhds he)).exists
  filter_upwards [aux m] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd n)]
  exact hn.trans_lt hm'
end SplitLimit
