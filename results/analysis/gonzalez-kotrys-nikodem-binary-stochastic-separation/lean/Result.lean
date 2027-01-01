import Separator
import Tuple
import EssSup
open Finset Set Filter MeasureTheory
noncomputable section
namespace StochSep
variable {E : Type*} {Ω : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace Ω]

/-- Sharp finite-dimensional stochastic sandwich criterion, with no external hypotheses. -/
theorem full_tuple [Module.Finite ℝ E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {D : Set E} {X Y : E→Ω→ℝ} (hD : Convex ℝ D)
    (hX : Process D X) (hY : Process D Y) :
    (∃ Z, Process D Z ∧ ConvexProc μ D Z ∧ Sandwich μ D X Y Z) ↔
      TupleTest μ D (Module.finrank ℝ E+1) X Y := by
  rw [tupleTest_iff_test]
  exact separation_bound hD hX hY

/-- Literal form of González–Kotrys–Nikodem (2016), Remark 2. -/
theorem remark2 {μ : Measure Ω} [IsProbabilityMeasure μ] {I : Set ℝ}
    (hI : Set.OrdConnected I) {X Y : ℝ→Ω→ℝ}
    (hX : Process I X) (hY : Process I Y) :
    (∃ Z, Process I Z ∧ ConvexProc μ I Z ∧ Sandwich μ I X Y Z) ↔
      BinaryTest μ I X Y := by
  rw [full_tuple hI.convex hX hY,Module.finrank_self]
  exact ⟨tuple_to_binary,binary_to_tuple⟩

end StochSep
