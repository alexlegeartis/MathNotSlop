import LonelyRunnerCover
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace OSP.LonelyRunner

/-- All distances from integer translates of a point on the real line. -/
def separated (x : ℝ) : Prop := ∀ z : ℤ, (1 : ℝ) / 16 ≤ |x - (z : ℝ)|

theorem goodTime_iff_separated (v a q : ℕ) (hq : 0 < q) :
    goodTime v (a,q) ↔ separated ((v : ℝ) * ((a : ℝ) / (q : ℝ))) := by
  let k := (v*a)/q
  let r := (v*a)%q
  have hr : r < q := Nat.mod_lt _ hq
  have Hq : (0 : ℝ) < q := by exact_mod_cast hq
  have Hrl : (0 : ℝ) ≤ r := by positivity
  have Hrh : (r : ℝ) < q := by exact_mod_cast hr
  have decomp : (v : ℝ) * (a : ℝ) = (r : ℝ) + (q : ℝ) * (k : ℝ) := by
    exact_mod_cast (Nat.mod_add_div (v*a) q).symm
  have split : (v : ℝ) * ((a : ℝ) / (q : ℝ)) = (k : ℝ) + (r : ℝ) / (q : ℝ) := by
    rw [← mul_div_assoc, div_eq_iff Hq.ne', add_mul, div_mul_cancel₀ _ Hq.ne']
    linarith
  have Hlo : (0 : ℝ) ≤ (r : ℝ) / q := div_nonneg Hrl Hq.le
  have Hhi : (r : ℝ) / q < 1 := (div_lt_iff₀ Hq).mpr (by simpa using Hrh)
  have bound : goodTime v (a,q) ↔ (1 : ℝ) / 16 ≤ (r : ℝ) / q ∧
      (1 : ℝ) / 16 ≤ 1 - (r : ℝ) / q := by
    change q ≤ 16 * min r (q-r) ↔ _
    rw [← Nat.mul_min_mul_left, le_min_iff]
    have Hsub : ((q-r : ℕ) : ℝ) = (q : ℝ) - (r : ℝ) := Nat.cast_sub hr.le
    have Hlast : (1 : ℝ) - (r : ℝ) / q = ((q : ℝ) - (r : ℝ)) / q := by
      rw [sub_div, div_self Hq.ne']
    rw [Hlast, le_div_iff₀ Hq, le_div_iff₀ Hq]
    constructor
    · rintro ⟨hl,hh⟩
      have hl' : (q : ℝ) ≤ 16 * (r : ℝ) := by exact_mod_cast hl
      have hh' : (q : ℝ) ≤ 16 * ((q - r : ℕ) : ℝ) := by exact_mod_cast hh
      rw [Hsub] at hh'
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hl,hh⟩
      constructor
      · have : (q : ℝ) ≤ 16 * (r : ℝ) := by linarith
        exact_mod_cast this
      · have : (q : ℝ) ≤ 16 * ((q - r : ℕ) : ℝ) := by rw [Hsub]; linarith
        exact_mod_cast this
  rw [bound, split]
  constructor
  · rintro ⟨hlo,hhi⟩ z
    by_cases hz : z ≤ (k : ℤ)
    · have hzr : (z : ℝ) ≤ (k : ℝ) := by exact_mod_cast hz
      exact (le_abs_self _).trans' (by linarith)
    · have hzs : (k : ℤ) + 1 ≤ z := by omega
      have hzr : (k : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hzs
      exact (neg_le_abs _).trans' (by linarith)
  · intro h
    have lo := h (k : ℤ)
    have hi := h ((k : ℤ)+1)
    push_cast at lo hi
    have e₁ : (k : ℝ) + (r : ℝ) / q - (k : ℝ) = (r : ℝ) / q := by linarith
    have e₂ : (k : ℝ) + (r : ℝ) / q - ((k : ℝ)+1) = (r : ℝ) / q - 1 := by linarith
    rw [e₁, abs_of_nonneg Hlo] at lo
    rw [e₂, abs_of_nonpos (sub_nonpos.mpr Hhi.le)] at hi
    exact ⟨lo, by linarith⟩

end OSP.LonelyRunner
#print axioms OSP.LonelyRunner.goodTime_iff_separated
