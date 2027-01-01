import ExpBound
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory
namespace SplitLimit
theorem mgf_center_step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Q R : Ω → ℝ} (hQ : Integrable Q μ) (hR : Integrable R μ)
    (hrem : ∀ᵐ x ∂μ, Q x ^ 2 * Real.exp |Q x| ≤ R x)
    (hmean : (∫ x, Q x ∂μ) + (∫ x, R x ∂μ) ≤ 0) :
    Integrable (fun x => Real.exp (Q x)) μ ∧ (∫ x, Real.exp (Q x) ∂μ) ≤ 1 := by
  have h : ∀ᵐ x ∂μ, Real.exp (Q x) ≤ 1 + Q x + R x :=
    hrem.mono fun x hx => (exp_quad_global (Q x)).trans (by linarith)
  have hc : Integrable (fun _ : Ω => (1:ℝ)) μ := integrable_const _
  have hu := (hc.add hQ).add hR
  have hi : Integrable (fun x => Real.exp (Q x)) μ := by
    refine hu.mono' (Real.continuous_exp.comp_aestronglyMeasurable hQ.aestronglyMeasurable) ?_
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hx
  refine ⟨hi, (integral_mono_ae hi hu h).trans ?_⟩
  change (∫ x, (((fun _ : Ω => (1:ℝ)) + Q) + R) x ∂μ) ≤ 1
  rw [integral_add' (hc.add hQ) hR, integral_add' hc hQ, integral_const]
  simp only [probReal_univ, one_smul]
  linarith
end SplitLimit
