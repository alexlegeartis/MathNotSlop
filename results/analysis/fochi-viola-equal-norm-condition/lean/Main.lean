import Sphere
import Sup
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
open scoped BigOperators
namespace FochiViola
universe u
noncomputable section

/-- Dimension of the actual finite sup-norm space, independent of its norm. -/
theorem rank_sup (n : ℕ) : Module.rank ℝ (SupVec n)=n := by
  rw [rank_fun']
  simp

/-- The actual ℓ∞⁴ norm cannot be an inner-product norm. -/
theorem sup4_not_inner_product : ¬Nonempty (InnerProductSpace ℝ (SupVec 4)) := by
  rintro ⟨H⟩
  let : InnerProductSpace ℝ (SupVec 4) := H
  obtain ⟨u,v,hn⟩:=sup4_nonparallelogram
  exact hn (parallelogram_law_with_norm ℝ u v)

/-- Exact negative answer to the 2013 characterization question:
the real four-dimensional sup-norm space satisfies the literal (C)
but does not possess a compatible inner product. -/
theorem characterization_refuted (BU : BorsukUlam3) :
    Module.rank ℝ (SupVec 4)=4 ∧ ConditionC (SupVec 4) ∧
      ¬Nonempty (InnerProductSpace ℝ (SupVec 4)) :=
  ⟨rank_sup 4,original_equal_norm_dimension_ge_four BU (by rw [rank_sup]; norm_num),sup4_not_inner_product⟩

/-- The original author's ℓ∞³ example is verified for its exact x,y.
This is older work credited to Fochi–Viola, not a new result. -/
theorem sup3_fails_CPrime : ¬ConditionCPrime (SupVec 3) := by
  intro H
  have P := H sourceX3 sourceY3 sourceX3_lt
  exact source_example_two_no_witness P

theorem sup3_fails_C : ¬ConditionC (SupVec 3) :=
  fun H=>sup3_fails_CPrime (conditions_equiv.mp H)

/-- The universal threshold 4 is sharp in the original range
dim ≥3, without attempting to classify individual 3D norms. -/
theorem sharp_threshold (BU : BorsukUlam3) :
    (∀(E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E],
      (4:Cardinal)≤Module.rank ℝ E→ConditionC E) ∧
      (Module.rank ℝ (SupVec 3)=3 ∧ ¬ConditionC (SupVec 3)) := by
  refine ⟨?_,rank_sup 3,sup3_fails_C⟩
  intro E _ _ h
  exact original_equal_norm_dimension_ge_four BU h

end

#print axioms FochiViola.lens_convex
#print axioms FochiViola.lens_closed
#print axioms FochiViola.lens_symmetric
#print axioms FochiViola.lens_nhds
#print axioms FochiViola.lens_bound
#print axioms FochiViola.lens_gauge_pos
#print axioms FochiViola.lens_gauge_continuous
#print axioms FochiViola.lens_gauge_even
#print axioms FochiViola.radial_gauge
#print axioms FochiViola.radial_odd
#print axioms FochiViola.radial_boundary
#print axioms FochiViola.radial_comp_continuous
#print axioms FochiViola.direction_continuous
#print axioms FochiViola.direction_antipode
#print axioms FochiViola.direction_nonzero
#print axioms FochiViola.conditions_equiv
#print axioms FochiViola.equal_norm_of_four_independent
#print axioms FochiViola.equal_norm_dimension_ge_four
#print axioms FochiViola.original_equal_norm_dimension_ge_four
#print axioms FochiViola.rank_sup
#print axioms FochiViola.sup4_nonparallelogram
#print axioms FochiViola.sup4_not_inner_product
#print axioms FochiViola.characterization_refuted
#print axioms FochiViola.sourceX3_lt
#print axioms FochiViola.source_example_two_no_witness
#print axioms FochiViola.sup3_fails_CPrime
#print axioms FochiViola.sup3_fails_C
#print axioms FochiViola.sharp_threshold

end FochiViola
