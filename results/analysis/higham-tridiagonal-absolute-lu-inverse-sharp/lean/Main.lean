import SharpFinal
open Matrix
open scoped Matrix
namespace Tridiag

/-- Higham's 1990 conjecture, with the dimension-free constant three. -/
theorem higham1990 {N : ℕ} {A L U : Matrix (Fin N) (Fin N) ℝ}
    (hd : RowDominant A) (hn : A.det ≠ 0) (ht : IsTridiagonal A)
    (hl : L.IsLowerTriangular) (hu : U.IsUpperTriangular)
    (he : A=L*U) (y : Fin N → ℝ) (hy : ∀ i, 0≤y i) :
    ‖(absM U⁻¹*absM L⁻¹)*ᵥ y‖ ≤ 3*‖absM A⁻¹ *ᵥ y‖ :=
  norm_le_three (abs_factors_nonneg U⁻¹ L⁻¹)
    (fun i j => (entrywise_bound hd hn ht hl hu he i j).2) y hy

#print axioms higham1990
#print axioms exists_LU
#print axioms entrywise_bound
#print axioms sharp_strict_rhs
#print axioms sharp_attained
#print axioms dimension_one
end Tridiag
