import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open Real
namespace SchurSupport
lemma window {v τ : ℝ} (ht : 0 < τ) (hv : |v| ≤ Real.log (1+τ)) :
    |Real.exp (-v)-1| ≤ τ := by
  have hp : 0 < 1+τ := by linarith
  have h := Real.exp_le_exp.mpr (abs_le.mp hv).2
  rw [Real.exp_log hp] at h
  have hu := Real.exp_le_exp.mpr (show -v ≤ Real.log (1+τ) by linarith [(abs_le.mp hv).1])
  rw [Real.exp_log hp] at hu
  have hl := one_div_le_one_div_of_le (Real.exp_pos v) h
  rw [one_div,one_div,← Real.exp_neg] at hl
  have hw : 1-τ ≤ (1+τ)⁻¹ := by
    rw [← one_div,le_div_iff₀ hp]
    nlinarith [sq_nonneg τ]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma spread {q v τ : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (ht : 0 < τ)
    (hv : |v| ≤ Real.log (1+τ)) :
    |q * Real.exp (-v)-q| ≤ τ := by
  rw [show q * Real.exp (-v)-q = q * (Real.exp (-v)-1) by ring, abs_mul, abs_of_nonneg hq]
  exact (mul_le_of_le_one_left (abs_nonneg _) hq').trans (window ht hv)

lemma smooth_window {H : ℝ → ℝ} (hl : ∀ x y, |H x-H y| ≤ |x-y|)
    {q v τ : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (ht : 0 < τ)
    (hv : |v| ≤ Real.log (1+τ)) :
    |H (Real.exp (Real.log q-v))-H q| ≤ τ := by
  rw [show Real.exp (Real.log q-v)=q*Real.exp (-v) by rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hq]]
  exact (hl _ _).trans (spread hq.le hq' ht hv)
end SchurSupport
