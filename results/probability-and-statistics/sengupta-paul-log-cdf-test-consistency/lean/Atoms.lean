import Quantile
import Mathlib.Tactic.NormNum
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
namespace SP
noncomputable section
def atoms : Measure ℝ := (2:ℝ≥0∞)⁻¹ • Measure.dirac (1:ℝ) + (2:ℝ≥0∞)⁻¹ • Measure.dirac (2:ℝ)
instance : IsProbabilityMeasure atoms := by
  constructor
  simp [atoms, Measure.add_apply,Measure.smul_apply,ENNReal.inv_two_add_inv_two]
lemma atoms_support : ∀ᵐ x ∂atoms, x = 1 ∨ x = 2 := by
  rw [ae_iff]
  simp [atoms, Measure.add_apply, Measure.smul_apply,Measure.dirac_apply]
lemma atoms_half (x : ℝ) (hl : 1 ≤ x) (hr : x < 2) : cdf atoms x = 1/2 := by
  rw [cdf_eq_real,Measure.real]
  simp [atoms, Measure.add_apply,Measure.smul_apply,Measure.dirac_apply,
    Set.indicator,hl,hr.not_ge,one_div]
lemma atoms_full : cdf atoms 2 = 1 := by
  rw [cdf_eq_real,Measure.real]
  norm_num [atoms,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply,
    Set.indicator,ENNReal.inv_two_add_inv_two]
lemma atoms_kink : 2*log (cdf atoms (3/2)) < log (cdf atoms 1) + log (cdf atoms 2) := by
  rw [atoms_half _ (by norm_num) (by norm_num),atoms_half _ le_rfl (by norm_num),atoms_full,log_one]
  linarith [Real.log_neg (by norm_num : (0:ℝ)<1/2) (by norm_num)]
end
end SP
