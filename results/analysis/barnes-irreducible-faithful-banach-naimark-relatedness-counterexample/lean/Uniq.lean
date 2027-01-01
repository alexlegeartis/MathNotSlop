import Wiener
open Filter
open scoped Topology
namespace Barnes
theorem zero_of_small_evals {c : ℕ → ℂ} (hc : Summable (fun n => ‖c n‖))
    (z : ℕ → ℂ) (hz : Tendsto z atTop (𝓝 0)) (hn : ∀ i, z i ≠ 0)
    (hu : ∀ i, ‖z i‖ ≤ 1) (he : ∀ i, evalSeq (z i) c = 0) : ∀ k, c k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let d := shift c k
    have hd : Summable (fun n => ‖d n‖) := shift_summable hc k
    let B := ∑' n, ‖shift d 1 n‖
    have hlim : Tendsto (fun i => ‖z i‖ * B) atTop (𝓝 0) := by
      simpa using hz.norm.mul_const B
    have hle : ∀ i, ‖d 0‖ ≤ ‖z i‖ * B := by
      intro i
      have hh := he i
      rw [eval_shift (hu i) hc k ih] at hh
      have hzero : evalSeq (z i) d = 0 := (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (hn i))
      rw [eval_head (hu i) hd, smul_eq_mul, mul_one] at hzero
      rw [eq_neg_of_add_eq_zero_left hzero, norm_neg, norm_mul]
      exact mul_le_mul_of_nonneg_left (eval_norm (hu i) (shift_summable hd 1)) (norm_nonneg _)
    have h0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hle)
    simpa [d,shift] using norm_le_zero_iff.mp h0
end Barnes
