import FinalChecks
open SignedExtrema
open Polynomial
namespace SignedExtrema

/-- Each valid outgoing arc is a monomial coefficient shift, not general polynomial convolution. -/
theorem outgoing_shift {S : Finset Pattern} {m : ℕ}
    (old : State S m → ℤ[X]) (s : State S m) (a : Choice m) (k : ℕ) :
    ((X : ℤ[X])^a.2.val * old s).coeff k =
      if a.2.val≤k then (old s).coeff (k-a.2.val) else 0 :=
  coeff_X_pow_mul' _ _ _

#check cameron_killpatrick
#check recover_eq_joint
#check recover_eq_major
#check J_zero
#check twentyEight_pairs
#check card_states
#check requests_card_le
#check pairGood_iff
#check admissible_iff
#check good_iff
#check table_eq
#check scatter_table
#check A_exact
#check sortEquiv
#check good_word_iff
#check sorted_positive_iff_gap
#check gapEquiv
#check admissibleHistEquiv
#check admissibleHist_weight
#check A_gap_cutoff
#check coeff_J_geometric
#check geometric_cancel
#check joint_recovery
#check J_support
#check J_major_eval
#check outgoing_shift
#check table_coeff_zero
#check table_coeff_bounds
#check recover_tri
#check all_operations_bound
#check totalStorage_bound
#check factor_coeff_bitBound
#check table_coeff_bitBound
#check output_coeff_bitBound
#check finalMagnitude_binary
#check marked_coeff_recovery
#check markedJ_support
#check markedMajor_eval
#check parity_projection

#print axioms cameron_killpatrick
#print axioms recover_eq_joint
#print axioms recover_eq_major
#print axioms J_zero
#print axioms twentyEight_pairs
#print axioms card_states
#print axioms requests_card_le
#print axioms pairGood_iff
#print axioms admissible_iff
#print axioms good_iff
#print axioms table_eq
#print axioms scatter_table
#print axioms A_exact
#print axioms sortEquiv
#print axioms good_word_iff
#print axioms sorted_positive_iff_gap
#print axioms gapEquiv
#print axioms admissibleHistEquiv
#print axioms admissibleHist_weight
#print axioms A_gap_cutoff
#print axioms coeff_J_geometric
#print axioms geometric_cancel
#print axioms joint_recovery
#print axioms J_support
#print axioms J_major_eval
#print axioms outgoing_shift
#print axioms table_coeff_zero
#print axioms table_coeff_bounds
#print axioms recover_tri
#print axioms all_operations_bound
#print axioms totalStorage_bound
#print axioms factor_coeff_bitBound
#print axioms table_coeff_bitBound
#print axioms output_coeff_bitBound
#print axioms finalMagnitude_binary
#print axioms marked_coeff_recovery
#print axioms markedJ_support
#print axioms markedMajor_eval
#print axioms parity_projection

end SignedExtrema
