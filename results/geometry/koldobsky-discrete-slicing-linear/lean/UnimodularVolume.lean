import LatticeSplit
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Group.Int.Units

open MeasureTheory
namespace KoldobskySplit

section Realification
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def mat (e : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ)) : Matrix ι ι ℤ :=
  LinearMap.toMatrix' e.toLinearMap

theorem mat_mul_symm (e : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ)) : mat e * mat e.symm = 1 := by
  rw [mat, mat, ← LinearMap.toMatrix'_comp]
  have h : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by ext x; simp
  rw [h, LinearMap.toMatrix'_id]

noncomputable def castMat (e : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ)) : Matrix ι ι ℝ :=
  (Int.castRingHom ℝ).mapMatrix (mat e)

theorem castMat_mul_symm (e : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ)) :
    castMat e * castMat e.symm = 1 := by
  simp only [castMat, ← map_mul, mat_mul_symm, map_one]

noncomputable def realify (e : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ)) :
    (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
  Matrix.toLin'OfInv (castMat_mul_symm e.symm) (castMat_mul_symm e)

theorem realify_apply_cast (e : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ)) (x : ι → ℤ) :
    realify e (fun i => (x i : ℝ)) = fun i => (e x i : ℝ) := by
  have h : Matrix.toLin' (mat e) x = e x := by simp [mat]
  ext i
  have hi := congrFun h i
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] at hi
  rw [← hi]
  simp [realify, castMat, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

theorem realify_volume (e : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ)) :
    Measure.map (realify e) volume = (volume : Measure (ι → ℝ)) := by
  have h := congrArg Matrix.det (mat_mul_symm e)
  rw [Matrix.det_mul, Matrix.det_one] at h
  have hdet := Int.eq_one_or_neg_one_of_mul_eq_one h
  have hr : (castMat e).det = 1 ∨ (castMat e).det = -1 := by
    unfold castMat
    rw [← (Int.castRingHom ℝ).map_det]
    rcases hdet with h|h <;> simp [h]
  change Measure.map (Matrix.toLin' (castMat e)) volume = volume
  rcases hr with h|h <;> rw [Real.map_matrix_volume_pi_eq_smul_volume_pi] <;> simp [h]

end Realification

noncomputable def squareChart (n : ℕ) (v : (Fin (n+1) → ℤ) →ₗ[ℤ] ℤ)
    (z : Fin (n+1) → ℤ) (hz : v z = 1) :
    (Fin (n+1) → ℤ) ≃ₗ[ℤ] (Fin (n+1) → ℤ) :=
  (chart n v z hz).trans <|
    (LinearEquiv.prodComm ℤ (Fin n → ℤ) ℤ).trans (Fin.consLinearEquiv ℤ fun _ => ℤ)

@[simp] theorem squareChart_zero (n : ℕ) (v : (Fin (n+1) → ℤ) →ₗ[ℤ] ℤ)
    (z : Fin (n+1) → ℤ) (hz : v z = 1) (x : Fin (n+1) → ℤ) :
    squareChart n v z hz x 0 = v x := by
  simp [squareChart]

#print axioms realify_volume
#print axioms squareChart_zero
end KoldobskySplit
