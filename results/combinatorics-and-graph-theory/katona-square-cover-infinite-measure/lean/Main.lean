import Lower
import Upper
import Atom
import PriorBridge
import Scale
import Mathlib.Topology.Metrizable.Uniformity
namespace Katona
open Set MeasureTheory
open scoped ENNReal
noncomputable section
open Classical
def edgeNum {X : Type} (E : Set (X × X)) (Y : Finset X) : ℕ :=
  ((Y ×ˢ Y).filter (fun z => z ∈ E)).card
/-- Katona's 1985 §5 Problem 2, measure clause counterexample, including exact dimension. 
The two arguments are known independent theorems specialized to the actual product law.
They are explicit hypotheses, not axioms. -/
theorem katona (Hf : FreeInput) (Hm : MixInput) :
    ∃ (T : Type) (met : MetricSpace T) (ms : MeasurableSpace T),
      letI : MetricSpace T := met
      letI : MeasurableSpace T := ms
      CompactSpace T ∧ BorelSpace T ∧
      ∃ (μ : Measure T) (E : Set (T × T)),
        IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧ IsCompact E ∧
        (∀ A : Set T, MeasurableSet A → 0 < μ A →
          ∃ B ⊆ A, MeasurableSet B ∧ 0 < μ B ∧ μ B < μ A) ∧
        (∀ x y : T, (x,y) ∈ E → (y,x) ∈ E) ∧
        (∀ Y : Finset T, edgeNum E Y ≤ 2*Y.card) ∧
        (∀ α : ℝ, 0 < α → α ≤ 1 → lam μ E α = ∞) ∧
        (∀ α : ℝ, 1 < α → lam μ E α = 0) := by
  choose K hf hk hq using fun j => chooseBlock Hf (rank j)
  let T := X K
  letI : CompactSpace T := isCompact_iff_compactSpace.mp (space_compact K hk)
  letI : MetricSpace T := TopologicalSpace.metrizableSpaceMetric T
  have Hmeas : ∀ j, MeasurableSet (K j) := fun j => (hk j).isClosed.measurableSet
  have hq0 (j : ℕ) : pi (K j) ≠ 0 := ((show (0:ℝ≥0∞)<3/4 from ENNReal.div_pos (by norm_num) (by simp)).trans (hq j)).ne'
  let μ := mix K pi weight
  letI : IsProbabilityMeasure μ := mix_prob K pi weight Hmeas hq0 weight_total
  letI : NullSingletonClass μ := ⟨mix_null K pi weight Hmeas⟩
  refine ⟨T,inferInstance,inferInstance,inferInstance,inferInstance,μ,edges rank K,
    inferInstance,inferInstance,edge_compact _ _ hk,?_,?_,?_,?_,?_⟩
  · intro A ha hp
    exact atomless μ A ha hp
  · intro x y h
    exact edge_symm _ _ h
  · intro Y
    exact all_edge_count _ _ hf Y
  · intro α hα hα'
    exact lower K Hm hk hq α hα'
  · intro α ha
    exact upper rank K weight hk hq0 weight_top ha
end
end Katona
#print axioms Katona.katona
#print axioms Katona.shift_mp
#print axioms Katona.all_edge_count
#print axioms Katona.lower
#print axioms Katona.upper
#print axioms Katona.lam_dyadic_limit
#print axioms Katona.rightCoords_map
#print axioms Katona.atomless
