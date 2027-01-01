import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace HardySupport
theorem series {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F : ℕ → α → E}
    (hi : ∀ i, Integrable (F i) μ) (hs : Summable fun i => ∫ x, ‖F i x‖ ∂μ) :
    Integrable (fun x => ∑' i, F i x) μ ∧
    (∀ᵐ x ∂μ, Summable fun i => ‖F i x‖) ∧
    HasSum (fun i => ∫ x, F i x ∂μ) (∫ x, ∑' i, F i x ∂μ) := by
  have hm (i : ℕ) : AEMeasurable (fun x => ‖F i x‖ₑ) μ := (hi i).1.enorm
  have hf : (∫⁻ x, ∑' i, ‖F i x‖ₑ ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hm]
    have he (i : ℕ) : ∫⁻ x, ‖F i x‖ₑ ∂μ = ‖∫ x, ‖F i x‖ ∂μ‖ₑ := by
      dsimp [enorm]
      rw [lintegral_coe_eq_integral _ (hi i).norm, ENNReal.coe_nnreal_eq, coe_nnnorm,
        Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg (F i x)))]
      simp only [coe_nnnorm]
    rw [funext he]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hs.abs)
  have ha : ∀ᵐ x ∂μ, Summable fun i => ‖F i x‖ := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hf] with x hx
    change Summable fun i => (‖F i x‖₊ : ℝ)
    rw [← ENNReal.tsum_coe_ne_top_iff_summable_coe]
    exact hx.ne
  refine ⟨⟨?_,?_⟩, ha, hasSum_integral_of_summable_integral_norm hi hs⟩
  · apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
      (f := fun n x => ∑ i ∈ Finset.range n, F i x)
    · intro n
      exact (integrable_finsetSum _ (fun i _ => hi i)).1
    · exact ha.mono fun x hx => hx.of_norm.hasSum.tendsto_sum_nat
  · exact lt_of_le_of_lt (lintegral_mono fun x => enorm_tsum_le_tsum_enorm) (lt_top_iff_ne_top.mpr hf)
end HardySupport
