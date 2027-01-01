import Marginal
import UnionProb

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace Branch.RTP
variable {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] (P : RTP (Θ:=Θ) μ)

/-- The finite-generation comparison for every deterministic revealed
history, with exactly the original marginal multiplicative factor. -/
theorem cut_section_bound (n : ℕ) (H : Hist Θ) (δ t : ℝ) :
    P.probPositive δ * Measure.infinitePi (fun _ : Depth n => P.law)
      {z : Depth n → ℝ | (H,z) ∈ exceedSet P.present P.weight n t} ≤
    Measure.infinitePi (fun _ : Depth n => P.law)
      {z : Depth n → ℝ | (H,z) ∈ exceedSet P.present P.weight n (t+δ)} := by
  rw [exceed_section,exceed_section]
  -- Use the exact finite/countable union comparison in the product of
  -- actual fixed-marginal measures, not a supplied inequality for the cut.
  apply union_prob P.law _ _
    (fun v => coordEvent_meas H n t v) (fun v => coordEvent_meas H n (t+δ) v)
    (P.probPositive_le_one δ)
  intro v
  classical
  unfold coordEvent
  split_ifs with h
  · have H' := P.marginal_tail δ (t-pathSum P.weight H [] v.val)
    unfold tail at H'
    simpa only [show t-pathSum P.weight H [] v.val+δ =
      t+δ-pathSum P.weight H [] v.val by ring] using H'
  · simp
end Branch.RTP
