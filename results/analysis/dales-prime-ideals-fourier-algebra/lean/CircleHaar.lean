import CircleChart
open MeasureTheory TopologicalSpace Set
namespace Dales
noncomputable section
local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩
def circleHaar : Measure Circle := Measure.haarMeasure (⊤ : PositiveCompacts Circle)
theorem circle_prob : IsProbabilityMeasure circleHaar := by
  constructor
  unfold circleHaar
  exact Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts Circle))
theorem chart_preserves : MeasurePreserving intChart (haar ℤ) circleHaar := by
  let m := Measure.map intChart (haar ℤ)
  have hm : IsProbabilityMeasure m := ⟨by
    unfold m; rw [Measure.map_apply intChart.continuous.measurable MeasurableSet.univ,Set.preimage_univ]
    exact measure_univ⟩
  letI : IsProbabilityMeasure m := hm
  letI : Measure.IsMulLeftInvariant (haar ℤ) := by
    unfold haar
    infer_instance
  letI : Measure.IsMulLeftInvariant m :=
    isMulLeftInvariant_map intEquiv.toMulHom intChart.continuous.measurable intEquiv.surjective
  refine ⟨intChart.continuous.measurable,?_⟩
  change m=circleHaar
  exact ((Measure.haarMeasure_eq_iff (⊤ : PositiveCompacts Circle) m).2 (by exact measure_univ)).symm

def circleA : Set (ℤ→ℂ) := {a | ∃ g : Circle→ℂ, Integrable g circleHaar ∧
  ∀ n : ℤ, a n = ∫ z, g z * (z:ℂ)^(-n) ∂circleHaar}
theorem source_A : actualA ℤ = circleA := by
  ext a
  exact int_fourier circleHaar chart_preserves a
end
end Dales
