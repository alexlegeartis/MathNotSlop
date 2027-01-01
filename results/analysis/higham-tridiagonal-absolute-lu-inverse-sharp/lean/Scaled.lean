import Normalized
import RowDom
import ColScale
import Invariance
open Matrix
namespace Tridiag
noncomputable section

variable {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
lemma scaled_global (hd : RowDominant A) (hn : A.det ≠ 0) :
    ∀ k, |supRatio A k| + |subRatio A k| ≤ 1 := by
  intro k
  by_cases hk:k < N
  · exact scaled_dom hd hn k hk
  · simp [supRatio,subRatio,show ¬ k+1 < N by omega,show ¬(0 < k ∧ k < N) by omega]

def D (A : Matrix (Fin N) (Fin N) ℝ) := Matrix.diagonal (fun i=>A i i)
def E (A : Matrix (Fin N) (Fin N) ℝ) := Matrix.diagonal (fun i=>(A i i)⁻¹)

lemma de (hd : RowDominant A) (hn : A.det ≠ 0) : D A*E A=1 := by
  simp only [D,E,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i=j
  · subst j; simp [diag_nonzero hd hn]
  · simp [Matrix.diagonal_apply,Matrix.one_apply,h]

lemma ed (hd : RowDominant A) (hn : A.det ≠ 0) : E A*D A=1 := by
  simp only [D,E,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i=j
  · subst j; simp [diag_nonzero hd hn]
  · simp [Matrix.diagonal_apply,Matrix.one_apply,h]

lemma scaled_pivots (hd : RowDominant A) (hn : A.det ≠ 0) (ht : IsTridiagonal A) :
    ∀ i < N, pivot (supRatio A) (subRatio A) i ≠ 0 := by
  intro k hk
  exact (weak_pivot (scaled_det hd hn ht) (fun k hk=>scaled_dom hd hn k hk) k hk).ne'

def Lref (A : Matrix (Fin N) (Fin N) ℝ) :=
  D A*lower N (supRatio A) (subRatio A)
def Uref (A : Matrix (Fin N) (Fin N) ℝ) :=
  upper N (supRatio A) (subRatio A)

lemma lref_tri : (Lref A).IsLowerTriangular :=
  (Matrix.blockTriangular_diagonal _).mul (lower_triangular N (supRatio A) (subRatio A))

lemma uref_tri : (Uref A).IsUpperTriangular := upper_triangular _ _ _

lemma ref_factor (hd : RowDominant A) (hn : A.det ≠ 0) (ht : IsTridiagonal A) :
    Lref A*Uref A=A := by
  unfold Lref Uref
  rw [Matrix.mul_assoc,factorLU (scaled_pivots hd hn ht)]
  exact (row_scale hd hn ht).symm

lemma lref_inv (hd : RowDominant A) (hn : A.det ≠ 0) :
    (Lref A)⁻¹=lInv N (supRatio A) (subRatio A)*E A := by
  unfold Lref
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_assoc,←Matrix.mul_assoc (lower N (supRatio A) (subRatio A)),
    lower_inverse,Matrix.one_mul,de hd hn]

lemma uref_inv (hd : RowDominant A) (hn : A.det ≠ 0) (ht : IsTridiagonal A) :
    (Uref A)⁻¹=uInv N (supRatio A) (subRatio A) :=
  upper_inv_eq (scaled_pivots hd hn ht)

lemma actual_inv (hd : RowDominant A) (hn : A.det ≠ 0) (ht : IsTridiagonal A) :
    A⁻¹=uInv N (supRatio A) (subRatio A)*(lInv N (supRatio A) (subRatio A)*E A) := by
  calc
    A⁻¹ = (Lref A*Uref A)⁻¹ := congrArg Inv.inv (ref_factor hd hn ht).symm
    _ = _ := by rw [Matrix.mul_inv_rev,uref_inv hd hn ht,lref_inv hd hn]

/-- Every weakly row-dominant nonsingular real tridiagonal matrix has
a no-pivot unit-lower triangular LU decomposition. -/
theorem exists_LU (hd : RowDominant A) (hn : A.det ≠ 0) (ht : IsTridiagonal A) :
    ∃ L U : Matrix (Fin N) (Fin N) ℝ,
      L.IsLowerTriangular ∧ U.IsUpperTriangular ∧ (∀ i,L i i=1) ∧ A=L*U := by
  let L := Lref A*E A
  let U := D A*Uref A
  refine ⟨L,U,?_,?_,?_,?_⟩
  · exact lref_tri.mul (Matrix.blockTriangular_diagonal _)
  · exact (Matrix.blockTriangular_diagonal _).mul uref_tri
  · intro i
    simp [L,Lref,D,E,Matrix.mul_diagonal,Matrix.diagonal_mul,lower_diag,diag_nonzero hd hn]
  · unfold L U
    rw [Matrix.mul_assoc,←Matrix.mul_assoc (E A),ed hd hn,Matrix.one_mul,ref_factor hd hn ht]

/-- Sharp entrywise estimate for every triangular factorization. -/
theorem entrywise_bound (hd : RowDominant A) (hn : A.det ≠ 0) (ht : IsTridiagonal A)
    {L U : Matrix (Fin N) (Fin N) ℝ}
    (hl : L.IsLowerTriangular) (hu : U.IsUpperTriangular) (hLU : A=L*U)
    (i j : Fin N) :
    absM A⁻¹ i j ≤ (absM U⁻¹*absM L⁻¹) i j ∧
      (absM U⁻¹*absM L⁻¹) i j ≤ 3*absM A⁻¹ i j := by
  constructor
  · rw [hLU,Matrix.mul_inv_rev]
    exact lower_entry U⁻¹ L⁻¹ i j
  · have H := weak_entry (scaled_det hd hn ht) (scaled_global hd hn) i j
    have H' := transfer_scale _ _ (fun k=> (A k k)⁻¹) i j H
    have hi := abs_invariant hl hu lref_tri uref_tri (hLU.symm.trans (ref_factor hd hn ht).symm)
      (by rw [←hLU]; exact hn)
    rw [hi,uref_inv hd hn ht,lref_inv hd hn,actual_inv hd hn ht]
    exact H'

end
end Tridiag
