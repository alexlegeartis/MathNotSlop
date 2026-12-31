import Triangle
import AtomicScope
import ConeInclusion
open scoped ENNReal BigOperators
open Set MeasureTheory Function
namespace CoverHart
noncomputable section

/-- The actual Cover–Hart class, on the four-point discrete Borel space,
contains precisely the displayed family for r∈[0,4]. -/
theorem four_actual_iff (r : ℝ) : CoverHartClass (special r)↔0≤r∧r≤4 :=
  (finiteCH_iff_actual (special r)).symm.trans (four_CH_iff r)

/-- First original question: the generated cone is strictly smaller,
even after taking its closure. -/
theorem original_cone_question :
    ∃L : Loss (Fin 4),CoverHartClass L ∧ L∉closure {L | GeneratedCone L} := by
  refine ⟨special 4,(four_actual_iff 4).2 (by norm_num),?_⟩
  intro H
  have hh := (four_closed_cone_iff 4).1 H
  norm_num at hh

theorem original_cone_nonclosure :
    ∃L : Loss (Fin 4),CoverHartClass L ∧ ¬GeneratedCone L := by
  obtain ⟨L,h,hc⟩ := original_cone_question
  exact ⟨L,h,fun hg=>hc (subset_closure hg)⟩

/-- Actual strict inclusion on the four-point discrete Borel space. -/
theorem strict_cone_inclusion_four :
    (∀L : Loss (Fin 4),GeneratedCone L→CoverHartClass L) ∧
    ∃L : Loss (Fin 4),CoverHartClass L ∧ ¬GeneratedCone L :=
  ⟨fun _ h=>cone_subset_actual_finite h,original_cone_nonclosure⟩

/-- Second original question: no asymmetric loss in the class on any
Hausdorff Borel space. -/
theorem original_symmetry_question {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] :
    ∀L : Loss X,CoverHartClass L→SymmetricLoss L := fun _ h=>symmetry_of_atomic_tests h.1 h.2.1 (actual_atomic_upper h)

/-- All companion conclusions in the note, including exact threshold
for the algebraic cone, its closure, and the negative definite family. -/
theorem sharp_thresholds (r : ℝ) :
    (CoverHartClass (special r) ↔ 0≤r∧r≤4) ∧
    (GeneratedCone (special r) ↔ 0≤r∧r≤3) ∧
    (special r∈closure {L | GeneratedCone L} ↔ 0≤r∧r≤3) ∧
    (NegDef (special r)↔0≤r∧r≤3) :=
  ⟨four_actual_iff r,four_cone_iff r,four_closed_cone_iff r,four_CND_iff r⟩

/-- The actual counterexample needs at least four points. In fact every
Cover–Hart loss on a Hausdorff space of at most three points is itself a
continuous nonnegative negative definite kernel, including pseudodistance
degeneracies. -/
theorem minimal_cardinality {X : Type*} [Fintype X] [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (hcard : Fintype.card X≤3) (L : Loss X)
    (h : CoverHartClass L) : NegDef L ∧ Continuous (fun x : X×X=>L x.1 x.2) ∧ GeneratedCone L :=
  ⟨small_actual_CND h hcard,continuous_of_discreteTopology,small_actual_in_cone h hcard⟩

end
end CoverHart
#print axioms CoverHart.original_cone_question
#print axioms CoverHart.original_cone_nonclosure
#print axioms CoverHart.original_symmetry_question
#print axioms CoverHart.sharp_thresholds
#print axioms CoverHart.minimal_cardinality
#print axioms CoverHart.three_point_euclidean
#print axioms CoverHart.sqrt_triangle_negDef
#print axioms CoverHart.twoAtom_radon
#print axioms CoverHart.atomic_upper
#print axioms CoverHart.finiteCH_iff_actual
#print axioms CoverHart.copositive_iff
#print axioms CoverHart.negDef_iff_direct
#print axioms CoverHart.cone_separator
#print axioms CoverHart.four_closed_cone_iff
#print axioms CoverHart.symmetry_of_atomic_tests
#print axioms CoverHart.twoAtom_outerRegular
#print axioms CoverHart.strict_cone_inclusion_four
#print axioms CoverHart.cone_subset_actual_finite
