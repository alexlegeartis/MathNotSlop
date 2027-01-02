import Conclusion
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Profinite
namespace RationalSeq
open Set Topology TopologicalSpace
abbrev Irr := {x : ℝ // Irrational x}
-- BKO 2.1(1), all metrizable spaces.
def BKOwhole : Prop := ∀ (X : Type) [TopologicalSpace X] [MetrizableSpace X],
  ∀ n : ℕ, 0<n → P3 (A n (univ : Set X))
theorem exact_question (hB : BKOwhole) (hp : StrictP)
    (hc : Covering C) (q : ℚ ≃ₜ ↥FBits)
    (habs : AbsP (K Irr) (K C)) :
    ¬ Nonempty (Sc Irr ≃ₜ Sc ℚ) :=
  question hc hp q (hB Irr 1 (by decide)) habs

def IsCompleteD (n : ℕ) {X : Type} [TopologicalSpace X] (T : Set X) :=
  D2 n T ∧ ∀ (Y : Type) [TopologicalSpace Y] [SecondCountableTopology Y]
    [PerfectlyNormalSpace Y], IsTopologicalBasis {s : Set Y | IsClopen s} →
    ∀ S : Set Y, D2 n S → ∃ f : Y → X, Continuous f ∧ f ⁻¹' T = S
theorem finite_bits_complete (hu : BKOupper C) {n : ℕ} (hn : 0<n) :
    IsCompleteD n (A n FBits) :=
  ⟨hu n hn _ bits_fs,fun _ _ _ _ h => reduction (cover_of_basis h) rowE hn⟩
theorem general_complete {Z : Type} [TopologicalSpace Z] [T2Space Z]
    (H : TraceInput Z) (D : CDHInput) (hu : BKOupper Z)
    (X : Set Z) (hX : FSigma X) (hg : ¬IsGδ X) {n : ℕ} (hn : 0<n) :
    IsCompleteD n (A n X) :=
  ⟨hu n hn X hX,fun _ _ _ _ h => trace_hardness H D X hX hg hn (cover_of_basis h)⟩
end RationalSeq
