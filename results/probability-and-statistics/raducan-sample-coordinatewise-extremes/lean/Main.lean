import Sparse
namespace RRRZ
/-- The literal sample-size expression in the note, with positive-integer support indexed from zero. -/
theorem sparseN_source_eq (k : ℕ) :
    sparseN k = ⌊(pmass k) ^ (-(5:ℝ)/2)⌋₊ := by
  unfold sparseN
  congr 1
  rw [show -(5:ℝ)/2=-(2+1/2) by ring,Real.rpow_neg (pmass_pos k).le,
    Real.rpow_add (pmass_pos k),Real.rpow_two,Real.sqrt_eq_rpow,one_div]
end RRRZ
#print axioms RRRZ.vector_leader_criterion
#print axioms RRRZ.vector_antileader_criterion
#print axioms RRRZ.vector_joint_criterion
#print axioms RRRZ.atomless_formula
#print axioms RRRZ.vector_joint
#print axioms RRRZ.vector_extremes
#print axioms RRRZ.independent_upper
#print axioms RRRZ.independent_lower
#print axioms RRRZ.conjecture1
#print axioms RRRZ.conjecture2_nat
#print axioms RRRZ.bounded_infinite_counterexample
#print axioms RRRZ.sparse_atom_mass
#print axioms RRRZ.sparse_tail_real
#print axioms RRRZ.sparseN_source_eq
#print axioms RRRZ.sparseN_tend
#print axioms RRRZ.sparse_limsup
#print axioms RRRZ.sparse_lower_zero
