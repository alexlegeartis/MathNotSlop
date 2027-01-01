import Series
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
namespace ZB
open PowerSeries Matrix
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
noncomputable def transMat (z : ι → ℕ) (v : R) : Matrix ι ι (PowerSeries R) :=
  1 - C v • Matrix.of (fun i j => kernel (Nat.dist (z i) (z j)))
lemma transUnit (z : ι → ℕ) (v : R) : IsUnit (transMat z v).det := by
  have hk (d : ℕ) : constantCoeff (kernel d : PowerSeries R) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,kernel,coeff_mk]
    simp
  have h : constantCoeff.mapMatrix (transMat z v) = 1 := by
    ext i j
    change constantCoeff (transMat z v i j) = _
    by_cases hij : i=j <;> simp [transMat, Matrix.one_apply, smul_eq_mul,hk,hij]
  rw [PowerSeries.isUnit_iff_constantCoeff,RingHom.map_det,h,Matrix.det_one]
  exact isUnit_one
lemma solveTrans (z : ι → ℕ) (v : R) (T : ι → PowerSeries R)
    (ht : ∀ i, T i = PowerSeries.mk (fun _ => (1:R)) +
      C v * ∑ j : ι, kernel (Nat.dist (z i) (z j)) * T j) :
    T = (transMat z v)⁻¹ *ᵥ (fun _ => PowerSeries.mk (fun _ => (1:R))) := by
  have eq : (transMat z v) *ᵥ T = fun _ => PowerSeries.mk (fun _ => (1:R)) := by
    rw [transMat,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec]
    funext i
    exact sub_eq_of_eq_add (ht i)
  rw [← eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (transUnit z v),Matrix.one_mulVec]
lemma kernel_geom (d : ℕ) : (kernel d : PowerSeries R) =
    X ^ max 1 d * PowerSeries.mk (fun _ => (1:R)) := by
  apply PowerSeries.ext
  intro k
  rw [kernel,coeff_mk,coeff_X_pow_mul',coeff_mk]
  simp [max_le_iff, and_comm,Nat.succ_le_iff]
lemma geom_one : (PowerSeries.mk (fun _ => (1:R))) * (1 - X) = 1 := by
  rw [mul_sub,mul_one]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply,constantCoeff_mk]
  | succ k => simp [coeff_succ_mul_X,coeff_mk]
end ZB
