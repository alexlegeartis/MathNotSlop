import EssInf
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Order.IsLUB
open MeasureTheory Set Filter ENNReal
namespace StochSep
variable {Ω : Type*} [MeasurableSpace Ω]
theorem boundedSup (μ : Measure Ω) [IsFiniteMeasure μ] (ι : Type*) : BoundedSupInput μ ι := by
  intro F hm hb
  let A : Set (Ω → ℝ≥0∞) := {f | Measurable f ∧ (∀ w, f w ≤ 1) ∧
    ∀ h : Ω → ℝ≥0∞, (∀ i, ∀ᵐ w ∂μ, F i w ≤ h w) → ∀ᵐ w ∂μ, f w ≤ h w}
  let I := fun f : Ω → ℝ≥0∞ => ∫⁻ w, f w ∂μ
  have hn : (I '' A).Nonempty :=
    ⟨_, (fun _ => 0), ⟨measurable_const, fun _ => zero_le_one,
      fun _ _ => Eventually.of_forall fun _ => zero_le⟩, rfl⟩
  obtain ⟨u, _, hu, hmem⟩ := exists_seq_tendsto_sSup hn (OrderTop.bddAbove _)
  choose f hf he using hmem
  let g := fun w => ⨆ n, f n w
  have hg : g ∈ A := by
    refine ⟨Measurable.iSup fun n => (hf n).1, fun w => iSup_le fun n => (hf n).2.1 w, ?_⟩
    intro h hh
    filter_upwards [ae_all_iff.mpr (fun n => (hf n).2.2 h hh)] with w hw
    exact iSup_le hw
  have hi : sSup (I '' A) ≤ I g := by
    apply le_of_tendsto hu
    exact Eventually.of_forall fun n => by
      rw [← he n]
      exact lintegral_mono fun w => le_iSup (fun k => f k w) n
  have hfin : I g ≠ ∞ := by
    apply ne_of_lt
    exact lt_of_le_of_lt (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) hg.2.1)
      (by simp [measure_lt_top])
  refine ⟨g, hg.1, hg.2.1, ?_, hg.2.2⟩
  intro i
  have hk : (fun w => max (g w) (F i w)) ∈ A := by
    refine ⟨hg.1.max (hm i), fun w => max_le (hg.2.1 w) (hb i w), ?_⟩
    intro h hh
    filter_upwards [hg.2.2 h hh, hh i] with w hw hw'
    exact max_le hw hw'
  have eq := ae_eq_of_ae_le_of_lintegral_le (μ := μ) (f := g)
    (g := fun w => max (g w) (F i w)) (Eventually.of_forall fun w => le_max_left _ _)
    hfin hk.1.aemeasurable ((le_sSup (mem_image_of_mem I hk)).trans hi)
  filter_upwards [eq] with w hw
  exact (le_max_right (g w) (F i w)).trans hw.ge
end StochSep
