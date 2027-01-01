import Model
import Mathlib.LinearAlgebra.Matrix.Block
open Matrix
namespace Tridiag
theorem abs_invariant {N : ℕ} {L U L' U' : Matrix (Fin N) (Fin N) ℝ}
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular)
    (hL' : L'.IsLowerTriangular) (hU' : U'.IsUpperTriangular)
    (he : L * U = L' * U') (hn : (L*U).det ≠ 0) :
    absM (U⁻¹) * absM (L⁻¹) = absM (U'⁻¹) * absM (L'⁻¹) := by
  have hn' : (L'*U').det ≠ 0 := he ▸ hn
  rw [Matrix.det_mul] at hn hn'
  have l := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hn)
  have u := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hn)
  have l' := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hn')
  have u' := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hn')
  letI : Invertible L := Matrix.invertibleOfIsUnitDet L l
  letI : Invertible U' := Matrix.invertibleOfIsUnitDet U' u'
  let D := L⁻¹ * L'
  have hd : D = U * U'⁻¹ := by
    calc
      D = L⁻¹ * (L' * U') * U'⁻¹ := by
        simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv U' u',Matrix.mul_one,D]
      _ = U * U'⁻¹ := by rw [← he,Matrix.nonsing_inv_mul_cancel_left L U l]
  have low : D.IsLowerTriangular := (Matrix.blockTriangular_inv_of_blockTriangular hL).mul hL'
  have up : D.IsUpperTriangular := by
    rw [hd]
    exact hU.mul (Matrix.blockTriangular_inv_of_blockTriangular hU')
  let d := fun i => D i i
  have diag : D = diagonal d := by
    ext i j
    rw [diagonal_apply]
    rcases lt_trichotomy i j with h|h|h
    · rw [if_neg h.ne]; exact low (i:=i) (j:=j) h
    · subst j; simp [d]
    · rw [if_neg h.ne']; exact up (i:=i) (j:=j) h
  have hu : U⁻¹ * diagonal d = U'⁻¹ := by
    rw [← diag,hd,Matrix.nonsing_inv_mul_cancel_left U _ u]
  have hl : diagonal d * L'⁻¹ = L⁻¹ := by
    rw [← diag]
    unfold D
    rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv L' l',Matrix.mul_one]
  ext i j
  rw [← hu,← hl,Matrix.mul_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp [absM,Matrix.diagonal_mul,Matrix.mul_diagonal,abs_mul,mul_assoc]
end Tridiag
