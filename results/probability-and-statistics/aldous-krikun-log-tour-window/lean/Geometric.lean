import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace AK
lemma geometric_window {s : ℝ} (hs : 0 < s) (M : ℕ) (D : ℝ) :
    Summable (fun n : ℕ => D * Real.exp (-s * ((M+n:ℕ):ℝ))) ∧
    (∑' n : ℕ, D * Real.exp (-s * ((M+n:ℕ):ℝ))) =
      D * Real.exp (-s * M) * (1 - Real.exp (-s))⁻¹ := by
  have hp := (Real.exp_pos (-s)).le
  have hl : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he : (fun n : ℕ => D * Real.exp (-s * ((M+n:ℕ):ℝ))) =
      (fun n : ℕ => D * Real.exp (-s * M) * Real.exp (-s)^n) := by
    funext n
    rw [Nat.cast_add,mul_add,Real.exp_add,mul_comm (-s) (n:ℝ),Real.exp_nat_mul,mul_assoc]
  rw [he]
  have H := (hasSum_geometric_of_lt_one hp hl).mul_left (D * Real.exp (-s * M))
  exact ⟨H.summable,H.tsum_eq⟩
end AK
