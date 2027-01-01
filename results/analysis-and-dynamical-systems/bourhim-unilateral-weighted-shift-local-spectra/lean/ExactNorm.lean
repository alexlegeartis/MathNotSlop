import Stages
import Power
import Mathlib.Tactic
namespace Bourhim.Iteration
variable (F : ∀ s : Stage, Correction s)
theorem recovery_witness (n : ℕ) :
    beta F (D F n+n) / beta F (D F n) = Real.exp 8 ^ n := by
  by_cases hn : n = 0
  · rw [hn, Nat.add_zero, div_self (beta_pos F _).ne', pow_zero]
  have hD : n ≤ D F n := by have h1 := m_ge F n; have h2 := D_large F n; omega
  rw [recovery_ratio F (j := n) (by omega) (by omega), recovery_start,
      ← Real.exp_sub, ← Real.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem exact_powers (n : ℕ) : ‖(weights F).S^n‖ = Real.exp 8 ^ n := by
  apply le_antisymm
  · apply (weights F).norm_le_ratio_bound n (by positivity)
    intro k
    rw [weights_beta,weights_beta,div_le_iff₀ (beta_pos F k)]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Nat.add_assoc, pow_succ', mul_assoc]
      exact (ratio_bound F (k+n)).trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)
  · have h := (weights F).ratio_le_norm n (D F n)
    rw [weights_beta, weights_beta, recovery_witness] at h
    exact h
end Bourhim.Iteration
