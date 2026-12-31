import Krylov
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace DB
open Matrix
set_option maxHeartbeats 0

/-- Executable Laplace expansion, separate from the permutation
definition of determinant. -/
def laplace : (n:Nat) → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0,_ => 1
  | n+1,A => ∑ j:Fin (n+1),(-1)^j.val * A 0 j * laplace n (A.submatrix Fin.succ j.succAbove)

theorem laplace_eq (n:Nat) (A:Matrix (Fin n) (Fin n) ℤ) :
    laplace n A=Matrix.det A := by
  induction n with
  | zero => simp [laplace]
  | succ n ih =>
    rw [Matrix.det_succ_row_zero]
    simp [laplace,ih]

/-- The exact determinant in the pinned note. The subsequent
nonzero eigenvector proof uses the checked integer dual instead. -/
theorem minor_determinant : Matrix.det (Matrix.of minor)=76 := by
  rw [←laplace_eq]
  decide

end DB
