import DensityHigh
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal Topology
namespace PB
variable {C : Type*} [MetricSpace C] [MeasurableSpace C] [BorelSpace C]
variable (T : CylinderSystem C) (μ : Measure C) (s : ℝ)
theorem null_transfer [OuterRegular μ] {A : Set C}
    (hA : μ A = 0) (hz : (μH[s] : Measure C) {x | L T μ s x = 0} = 0) :
    (μH[s] : Measure C) A = 0 := by
  let B := fun n => {x | x ∈ A ∧ rho n < L T μ s x}
  have hn (n : ℕ) : (μH[s] : Measure C) (B n) = 0 := by
    have hsub : B n ⊆ A := fun _ hx => hx.1
    have h := high_comparison T μ s (A:=B n) (rho_pos n)
      (by unfold rho; exact ENNReal.ofReal_lt_top) (fun _ hx => hx.2)
    have he := (h.trans (measure_mono hsub)).trans hA.le
    exact (mul_eq_zero.mp (le_bot_iff.mp he)).resolve_left (rho_pos n).ne'
  refine measure_mono_null ?_ (measure_union_null hz (measure_iUnion_null hn))
  intro x hx
  by_cases he : L T μ s x = 0
  · exact Or.inl he
  obtain ⟨n,h⟩ := (rho_zero.eventually (gt_mem_nhds (pos_of_ne_zero he))).exists
  exact Or.inr (mem_iUnion.mpr ⟨n,hx,h⟩)
end PB
