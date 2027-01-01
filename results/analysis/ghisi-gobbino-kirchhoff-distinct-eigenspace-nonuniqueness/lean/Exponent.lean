import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace Departure
theorem choose_exponent {a : ℝ} (ha : 0 < a) (hu : a < 1) (N : ℕ) :
    ∃ k : ℕ, N < k ∧ a < (k:ℝ)/(k+2) ∧ (k:ℝ)/(k+2) < 1 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (N:ℝ) (2*a/(1-a)))
  have hN : (N:ℝ) < k := (le_max_left _ _).trans_lt hk
  have he := (div_lt_iff₀ (sub_pos.mpr hu)).mp ((le_max_right _ _).trans_lt hk)
  have hp : (0:ℝ) < k + 2 := by positivity
  exact ⟨k,by exact_mod_cast hN,(lt_div_iff₀ hp).mpr (by linarith),
    (div_lt_iff₀ hp).mpr (by linarith)⟩
end Departure
