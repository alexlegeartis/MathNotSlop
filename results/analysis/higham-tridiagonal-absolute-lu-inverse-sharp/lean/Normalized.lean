import FactorLU
import Entry
import Pivot
import Transfer
import Mathlib.LinearAlgebra.Matrix.Block
open Matrix
namespace Tridiag

lemma lower_triangular (N : ℕ) (a b : ℕ → ℝ) :
    (lower N a b).IsLowerTriangular := by
  intro i j h
  change i < j at h
  have H : i.val < j.val := h
  simp [lower,h.ne,show i.val ≠ j.val+1 by omega]

lemma upper_triangular (N : ℕ) (a b : ℕ → ℝ) :
    (upper N a b).IsUpperTriangular := by
  intro i j h
  change j < i at h
  have H : j.val < i.val := h
  simp [upper,h.ne',show j.val ≠ i.val+1 by omega]

lemma lower_diag (N : ℕ) (a b : ℕ → ℝ) (i : Fin N) :
    lower N a b i i=1 := by simp [lower]

lemma norm_tridiagonal (N : ℕ) (a b : ℕ → ℝ) :
    IsTridiagonal (normMatrix N a b) := by
  intro i j h h' h''
  simp [normMatrix,h,h',h'']

lemma lower_inv_eq (N : ℕ) (a b : ℕ → ℝ) :
    (lower N a b)⁻¹=lInv N a b :=
  Matrix.inv_eq_right_inv (lower_inverse a b)

lemma upper_inv_eq {N : ℕ} {a b : ℕ → ℝ} (hp : ∀ i < N, pivot a b i ≠ 0) :
    (upper N a b)⁻¹=uInv N a b :=
  Matrix.inv_eq_right_inv (upper_inverse hp)

lemma norm_rightInv {N : ℕ} {a b : ℕ → ℝ} (hp : ∀ i < N, pivot a b i ≠ 0) :
    normMatrix N a b * (uInv N a b*lInv N a b)=1 := by
  rw [←factorLU hp,Matrix.mul_assoc,←Matrix.mul_assoc (upper N a b),
    upper_inverse hp,Matrix.one_mul,lower_inverse]

lemma norm_inv_eq {N : ℕ} {a b : ℕ → ℝ} (hp : ∀ i < N, pivot a b i ≠ 0) :
    (normMatrix N a b)⁻¹=uInv N a b*lInv N a b :=
  Matrix.inv_eq_right_inv (norm_rightInv hp)

lemma norm_det {N : ℕ} {a b : ℕ → ℝ} (hp : ∀ i < N, pivot a b i ≠ 0) :
    (normMatrix N a b).det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse (norm_rightInv hp)

theorem weak_entry {N : ℕ} {a b : ℕ → ℝ}
    (hdet : (normMatrix N a b).det ≠ 0)
    (hdom : ∀ i, |a i|+|b i| ≤ 1) (i j : Fin N) :
    (absM (uInv N a b)*absM (lInv N a b)) i j ≤
      3*|(uInv N a b*lInv N a b) i j| := by
  apply weak_transfer (fun k hk => (weak_pivot hdet (fun k _=>hdom k) k hk).ne') i j
  intro t ht ht1
  apply strict_entry _ i j
  intro k
  simp only [scale,abs_mul,abs_of_nonneg ht,←mul_add]
  exact (mul_le_mul_of_nonneg_left (hdom k) ht).trans_lt (by simpa using ht1)

end Tridiag
