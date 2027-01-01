import Core
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
open MeasureTheory Set Real
namespace WAT
noncomputable section
-- Canonical representative of the conjugate angle in [0,2π).
def negPhase (z : ℂ) : ℝ :=
  if -z.arg < 0 then -z.arg + 2*π else -z.arg
lemma negPhase_meas : Measurable negPhase :=
  Measurable.ite (measurableSet_lt Complex.measurable_arg.neg measurable_const)
    (Complex.measurable_arg.neg.add measurable_const) Complex.measurable_arg.neg
lemma negPhase_range (z : ℂ) : negPhase z ∈ Ico 0 (2*π) := by
  have ha := Complex.neg_pi_lt_arg z
  have hb := Complex.arg_le_pi z
  unfold negPhase
  split <;> constructor <;> linarith [Real.pi_pos]
lemma cis_negPhase {z : ℂ} (hz : ‖z‖ = 1) : cis (-negPhase z) = z := by
  have h : cis z.arg = z := by
    simpa [cis,hz] using Complex.norm_mul_exp_arg_mul_I z
  have hp : cis (2*π) = 1 := by
    unfold cis
    push_cast
    exact Complex.exp_two_pi_mul_I
  unfold negPhase
  split
  · rw [show -(-z.arg + 2*π) = z.arg + -(2*π) by ring,cis_add,cis_neg,hp,inv_one,mul_one,h]
  · rw [neg_neg,h]
lemma boundary_moments {σ : Measure ℝ} {b : ℝ → ℂ}
    (hb : Measurable b) (hu : ∀ᵐ t ∂σ, ‖b t‖ = 1) (n : ℕ) :
    moment (σ.map (negPhase ∘ b)) n = ∫ s, b s ^ n ∂σ := by
  have hc : Continuous (fun t : ℝ => cis (-t)^n) := (cis_cont.comp continuous_neg).pow n
  unfold moment
  rw [integral_map (negPhase_meas.comp hb).aemeasurable hc.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hu] with s h
  simp only [Function.comp_apply,cis_negPhase h]
end
end WAT
