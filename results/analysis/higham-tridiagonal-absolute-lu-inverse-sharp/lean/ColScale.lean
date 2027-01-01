import Model
open Matrix Finset
namespace Tridiag
theorem abs_right_diag {N : ℕ} (X : Matrix (Fin N) (Fin N) ℝ) (d : Fin N → ℝ) :
    absM (X * diagonal d) = absM X * diagonal (fun i => |d i|) := by
  ext i j
  simp [absM, Matrix.mul_diagonal, abs_mul]
theorem transfer_scale {N : ℕ} (U L : Matrix (Fin N) (Fin N) ℝ) (d : Fin N → ℝ)
    (i j : Fin N) (h : (absM U * absM L) i j ≤ 3 * |(U * L) i j|) :
    (absM U * absM (L * diagonal d)) i j ≤ 3 * |(U * (L * diagonal d)) i j| := by
  rw [abs_right_diag,←Matrix.mul_assoc,←Matrix.mul_assoc U L,Matrix.mul_diagonal,
      Matrix.mul_diagonal,abs_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
end Tridiag
