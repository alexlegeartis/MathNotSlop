import CombPosets
import RowExact
import Growth

namespace DY
open Filter Topology Finset
noncomputable section

/-- The source presents permutations as position-to-value words.
321 is self-inverse, so the exact pattern predicate is unchanged. -/
theorem avoid_symm {N:ℕ} (p:Perm N) (h:Avoid321 p) : Avoid321 p.symm := by
  intro a b c hab hbc hcb hba
  apply h (p.symm c) (p.symm b) (p.symm a) hcb hba
  · simpa using hab
  · simpa using hbc

theorem avoid_inverse_iff {N:ℕ} (p:Perm N) : Avoid321 p↔Avoid321 p.symm :=
  ⟨avoid_symm p,fun h=>by simpa using avoid_symm p.symm h⟩

/-- Literal transitive alpha comb order, used for the growth
statement rather than merely the generating constraints. -/
def literalAlphaCount (s t:ℕ) : ℕ := countGood (chainOrder (alphaEdges s t))

theorem alpha_literal_growth :
    Tendsto (fun s:ℕ=>(literalAlphaCount s 2:ℝ)^(1/(s:ℝ))) atTop (𝓝 (27/4:ℝ)) := by
  simpa only [literalAlphaCount,count_chain,aRow] using alpha_two_row_growth

#print axioms avoid_inverse_iff
#print axioms countLT_enum
#print axioms countLE_enum
#print axioms excedance_iff_pos_lt
#print axioms canonical_of_two_classes
#print axioms posPerm_compare
#print axioms recover_perm
#print axioms canonicalEquiv
#print axioms boundedEquiv
#print axioms empty_barrier
#print axioms choose_zero_top_nonnegative
#print axioms determinant_formula
#print axioms poset_determinant
#print axioms alpha_coord_iff
#print axioms beta_coord_iff
#print axioms alpha_covers
#print axioms beta_covers
#print axioms alpha_poset_formula
#print axioms beta_poset_formula
#print axioms twoRowEquiv
#print axioms row_upper
#print axioms finite_block_lower
#print axioms factErr_bounds
#print axioms factErr_tends
#print axioms choose_log_limit
#print axioms alpha_literal_growth
#check poset_determinant
#check alpha_poset_formula
#check beta_poset_formula
#check twoRow_count
#check alpha_literal_growth
#print Kreweras
#print NaturalPoset
#print Avoid321
#print GoodPerm
#print lowerRaw
#print lower
#print upper
#print barrierMatrix
#print contribution

end
end DY
