import LogLimit
import Minimum
import Saturation
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace HJ
-- Complete original answer. The source inputs are genuine known HJ CMJ
-- law/recurrence/stop/saturation facts and the general marked-renewal and
-- strong-law results, with no premise on the disputed protection-depth tail.
theorem protection_exponent {m : ℕ} (hm : 2≤m) {μ : Measure (Sample m)}
    [IsProbabilityMeasure μ] {f : ℝ→ℝ} {h : ℕ→ℝ→ℝ}
    (facts : BirthFacts μ) (rn : RenewalInput μ) (mix : SourceMix μ f h)
    (sat : ∀ θ, MinPoint m θ → SatTimeLaw (show 0<m by omega) μ (rate m θ)) :
    ∃! θ, MinPoint m θ ∧
      (∀ k : ℕ, 1≤k → θ/(1+θ)*Real.exp (-(rate m θ*(k:ℝ)))≤P μ k) ∧
      Tendsto (logRate (P μ)) atTop (𝓝 (rate m θ)) := by
  obtain ⟨θ,opt,hunique⟩ := unique_minimum hm
  have H := protection_rate_at facts rn hm mix opt
    (birth_from_saturation (show 0<m by omega) (rate_pos hm opt.1 opt.2.1) (sat θ opt))
  exact ⟨θ, ⟨opt,H⟩,fun x hx => hunique x hx.1⟩

#print axioms HJ.unique_minimum
#print axioms HJ.selected_factor
#print axioms HJ.block_iid
#print axioms HJ.birth_from_saturation
#print axioms HJ.mean_block_exists
#print axioms HJ.M_tail_rate
#print axioms HJ.covered_subset
#print axioms HJ.uniform_gap
#print axioms HJ.Recurrence.band_to_zero
#print axioms HJ.Recurrence.zero_to_super
#print axioms HJ.early_super
#print axioms HJ.P_lower
#print axioms HJ.P_upper
#print axioms HJ.protection_exponent
end HJ
