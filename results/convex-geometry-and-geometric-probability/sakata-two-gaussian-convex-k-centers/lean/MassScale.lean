import Base
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
namespace Sakata
open MeasureTheory Set Real
noncomputable section
def mass (ρ : ℝ) := ∫ t : ℝ, G ρ t
def massInterval (ρ A : ℝ) := ∫ t in Icc (-A) A, G ρ t
lemma G_scale (ρ : ℝ) (h : 0 < ρ) : G ρ = fun t => G 1 (t / ρ) := by
  ext t
  unfold G
  congr 1
  field_simp
lemma mass_scale (ρ : ℝ) (h : 0 < ρ) : mass ρ = ρ * mass 1 := by
  unfold mass
  rw [G_scale ρ h, Measure.integral_comp_div, abs_of_pos h, smul_eq_mul]
lemma massInterval_scale (ρ A : ℝ) (h : 0 < ρ) (ha : 0 ≤ A) :
    massInterval ρ A = ρ * massInterval 1 (A/ρ) := by
  have hb := div_nonneg ha h.le
  unfold massInterval
  rw [G_scale ρ h, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self ha),
    intervalIntegral.integral_comp_div (G 1) h.ne', neg_div, smul_eq_mul,
    intervalIntegral.integral_of_le (neg_le_self hb), integral_Icc_eq_integral_Ioc]
lemma mass_shift (ρ x A : ℝ) (ha : 0 ≤ A) :
    (∫ t in Icc (x-A) (x+A), G ρ (x-t)) = massInterval ρ A := by
  unfold massInterval
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (show x-A ≤ x+A by linarith),
    intervalIntegral.integral_comp_sub_left (G ρ) x, show x-(x+A) = -A by ring,
    show x-(x-A) = A by ring, intervalIntegral.integral_of_le (neg_le_self ha),
    integral_Icc_eq_integral_Ioc]
end
end Sakata
