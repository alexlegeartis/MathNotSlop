import RTP

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace Branch.RTP
variable {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] (P : RTP (Θ:=Θ) μ)

noncomputable def tail (t : ℝ) : ℝ≥0∞ := P.law (Ioi t)
noncomputable def probPositive (δ : ℝ) : ℝ≥0∞ := μ (P.positiveEvent δ)

lemma probPositive_le_one (δ : ℝ) : P.probPositive δ ≤ 1 := prob_le_one

/-- At the first cut a history with one sufficiently positive child already
has conditional upper-tail probability at least the unconditional tail.
This is the measurable product-law form of choosing that child; we never
need a measurable argmax or attained supremum. -/
theorem firstCut_lower (δ t : ℝ) (H : Hist Θ)
    (hH : H ∈ P.positiveHistory δ) :
    P.tail t ≤ Measure.infinitePi (fun _ : Depth 1 => P.law)
      {z : Depth 1 → ℝ | (H,z) ∈ exceedSet P.present P.weight 1 (t+δ)} := by
  obtain ⟨i,hi,hw⟩ := hH
  let v : Depth 1 := ⟨[i],by simp⟩
  let ν := Measure.infinitePi (fun _ : Depth 1 => P.law)
  have he : ν ((fun z : Depth 1→ℝ => z v) ⁻¹' Ioi t) = P.tail t := by
    rw [← Measure.map_apply (measurable_pi_apply v) measurableSet_Ioi,
      Measure.infinitePi_map_eval]
    rfl
  rw [← he]
  apply measure_mono
  intro z hz
  change t < z v at hz
  change ∃ w : Depth 1, pathLive P.present H [] w.val ∧
    t+δ < pathSum P.weight H [] w.val + z w
  refine ⟨v,?_,?_⟩
  · simp [v,pathLive,hi]
  · simp only [v,pathSum,add_zero]
    linarith

/-- The marginal fixed-point tail comparison. The proof uses the actual
finite-depth product measure and the event of some positive child. -/
theorem marginal_tail (δ t : ℝ) :
    P.probPositive δ * P.tail t ≤ P.tail (t+δ) := by
  have R : P.tail (t+δ) =
      ∫⁻ H, Measure.infinitePi (fun _ : Depth 1 => P.law)
        {z : Depth 1 → ℝ | (H,z) ∈ exceedSet P.present P.weight 1 (t+δ)} ∂μ.map (P.upper 1) := by
    unfold tail
    rw [P.law_tail,P.root_integral 1 (by norm_num)]
  rw [R,probPositive, ← P.positive_cut δ]
  calc
    _ = ∫⁻ H, (P.positiveHistory δ).indicator (fun _ => P.tail t) H ∂μ.map (P.upper 1) := by
      rw [lintegral_indicator_const (P.positiveHistory_meas δ),mul_comm]
    _ ≤ _ := by
      apply lintegral_mono
      intro H
      classical
      by_cases h : H ∈ P.positiveHistory δ
      · rw [indicator_of_mem h]
        exact P.firstCut_lower δ t H h
      · rw [indicator_of_notMem h]
        exact bot_le

end Branch.RTP
