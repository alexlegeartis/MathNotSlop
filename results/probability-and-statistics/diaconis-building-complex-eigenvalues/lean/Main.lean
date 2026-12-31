import ActualPositive
import MinorDet
import Independence

namespace DB
open Polynomial

theorem exact_mask_count : maskList.length=67 ∧ maskList.Nodup := by decide

/-- Exact root count as in the original statement, with a direct
quadratic rather than an externally assumed FTA. -/
theorem quintic_exact_roots :
    ∃ a b c:ℝ, ∃ z:ℂ, a<b ∧ b<c ∧ z.im≠0 ∧
      Q a=0 ∧ Q b=0 ∧ Q c=0 ∧ Q z=0 ∧ Q (star z)=0 ∧
      (∀ w:ℂ,Q w=0→w=(a:ℂ)∨w=(b:ℂ)∨w=(c:ℂ)∨w=z∨w=star z) ∧
      pC.roots.Nodup :=
  quintic_five_distinct exists_nonreal_direct

#print axioms decode_xor
#print axioms mask_table_closed
#print axioms exact_mask_count
#print axioms flagEquiv
#print axioms actual_flag_count
#print axioms selected_span
#print axioms selected_dimensions
#print axioms selected_distinct
#print axioms selected_nearest
#print axioms mem_support
#print axioms initial_column
#print axioms col_recurrence_data
#print axioms col_relation_data
#print axioms minor_data
#print axioms minor_determinant
#print axioms inverse_data
#print axioms krylov_coeffs_unique
#print axioms quintic_exact_roots
#print axioms actual_nearest
#print axioms actual_matrix_definition
#print axioms diaconis_example
#print axioms actual_all_positive
#print axioms actual_proper_positive
#check diaconis_example
#check actual_all_positive
#check actual_proper_positive
#print AllFaceProjections
#print SpectralOpenness

end DB
