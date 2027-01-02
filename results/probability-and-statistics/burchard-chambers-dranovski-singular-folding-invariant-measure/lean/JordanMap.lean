import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.Measure.MutuallySingular
open MeasureTheory MeasureTheory.Measure Set
namespace FoldDK
variable {X : Type*} [MeasurableSpace X] {T : X → X}
noncomputable def pushJ (e : MeasurableEmbedding T) (d : JordanDecomposition X) :
    JordanDecomposition X where
  posPart := d.posPart.map T
  negPart := d.negPart.map T
  posPart_finite := d.posPart.isFiniteMeasure_map T
  negPart_finite := d.negPart.isFiniteMeasure_map T
  mutuallySingular := e.mutuallySingular_map d.mutuallySingular
lemma pushJ_eq (e : MeasurableEmbedding T) (d : JordanDecomposition X) :
    (pushJ e d).toSignedMeasure = d.toSignedMeasure.map T := by
  ext1 A hA
  rw [VectorMeasure.map_apply _ e.measurable hA]
  simp only [JordanDecomposition.toSignedMeasure, pushJ, toSignedMeasure_sub_apply hA,
    toSignedMeasure_sub_apply (e.measurable hA), Measure.real, Measure.map_apply e.measurable hA]
lemma invariant_parts (e : MeasurableEmbedding T) (J : SignedMeasure X)
    (h : J.map T = J) :
    J.toJordanDecomposition.posPart.map T = J.toJordanDecomposition.posPart ∧
    J.toJordanDecomposition.negPart.map T = J.toJordanDecomposition.negPart := by
  have eq : pushJ e J.toJordanDecomposition = J.toJordanDecomposition := by
    apply JordanDecomposition.toSignedMeasure_injective
    rw [pushJ_eq,SignedMeasure.toSignedMeasure_toJordanDecomposition,h]
  exact ⟨congrArg JordanDecomposition.posPart eq,congrArg JordanDecomposition.negPart eq⟩
lemma signed_uniq (e : MeasurableEmbedding T)
    (uniq : ∀ μ ν : Measure X, IsFiniteMeasure μ → IsFiniteMeasure ν →
      μ.map T = μ → ν.map T = ν → μ.real univ = ν.real univ → μ = ν)
    (J : SignedMeasure X) (h : J.map T = J) (mass : J univ = 0) : J = 0 := by
  obtain ⟨a,b⟩ := invariant_parts e J h
  have m : J.toJordanDecomposition.toSignedMeasure univ = 0 := by simpa using mass
  rw [JordanDecomposition.toSignedMeasure,toSignedMeasure_sub_apply MeasurableSet.univ] at m
  have eq := uniq _ _ inferInstance inferInstance a b (sub_eq_zero.mp m)
  calc
    J = J.toJordanDecomposition.toSignedMeasure :=
      (SignedMeasure.toSignedMeasure_toJordanDecomposition J).symm
    _ = 0 := by
      unfold JordanDecomposition.toSignedMeasure
      exact sub_eq_zero.mpr (toSignedMeasure_eq_toSignedMeasure_iff.mpr eq)
end FoldDK
