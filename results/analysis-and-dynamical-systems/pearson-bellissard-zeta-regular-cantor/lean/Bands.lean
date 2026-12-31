import DensityLow
open Set MeasureTheory
open scoped ENNReal
namespace PB
theorem glue_bands {C : Type*} [MeasurableSpace C] (μ ν : Measure C)
    (r : ℝ≥0∞) (A : Set C) (B : ℕ → Set C)
    (hm : ∀ n, MeasurableSet (B n)) (hu : A = ⋃ n, B n)
    (hle : ∀ n S, MeasurableSet S → S ⊆ B n → μ S ≤ r * ν S) :
    μ A ≤ r * ν A := by
  have hd : ∀ n, MeasurableSet (disjointed B n) := MeasurableSet.disjointed hm
  have he (σ : Measure C) : σ A = ∑' n, σ (disjointed B n) := by
    rw [← measure_iUnion (disjoint_disjointed _) hd, iUnion_disjointed, hu]
  rw [he μ, he ν, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun n => hle n _ (hd n) (disjointed_subset B n)

theorem band_estimate {l m h integral r : ℝ≥0∞}
    (hl : l ≠ 0) (hf : l ≠ ∞)
    (hh : l*h ≤ m) (hm : m ≤ (r*l)*h)
    (hi : l*integral ≤ m) (hu : m ≤ (r*l)*integral) :
    h ≤ r*integral ∧ integral ≤ r*h := by
  constructor
  · apply (ENNReal.mul_le_mul_iff_right hl hf).mp
    rw [← mul_assoc, mul_comm l r]
    exact hh.trans hu
  · apply (ENNReal.mul_le_mul_iff_right hl hf).mp
    rw [← mul_assoc, mul_comm l r]
    exact hi.trans hm
end PB
