import Core
import Mathlib.Tactic
namespace MaximaThreshold
open Real
theorem cutoff {C c : ℝ} (hc : 1 < c) {K : ℕ}
    (hk : ⌈log C / log c⌉₊ - 1 ≤ K) : C ≤ c ^ (K+1) := by
  have hp : 0 < c := by linarith
  by_cases h : 0 < C
  · have hn : ⌈log C / log c⌉₊ ≤ K+1 := by omega
    have hu : log C / log c ≤ ((K+1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hn)
    apply (Real.log_le_log_iff h (pow_pos hp _)).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ (Real.log_pos hc)).mp hu
  · exact (le_of_not_gt h).trans (pow_pos hp _).le
end MaximaThreshold
