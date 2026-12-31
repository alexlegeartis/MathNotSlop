import EnergyCore
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Fintype.Sigma

open Matrix BigOperators
namespace ACH
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem hermitian_transpose {A : Matrix ι ι ℝ} (h : A.IsHermitian) : Aᵀ=A := by
  simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using h

theorem hermitian_of_transpose {A : Matrix ι ι ℝ} (h : Aᵀ=A) : A.IsHermitian := by
  simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using h

theorem hermitian_add' {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A+B).IsHermitian := by
  apply hermitian_of_transpose
  rw [Matrix.transpose_add,hermitian_transpose hA,hermitian_transpose hB]

theorem hermitian_submatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : κ→ι) :
    (A.submatrix f f).IsHermitian := by
  apply hermitian_of_transpose
  ext i j
  exact congrArg (fun M : Matrix ι ι ℝ => M (f i) (f j)) (hermitian_transpose hA)

/-- Any actual orthogonal diagonalization, with no eigenvalue ordering
condition, has energy equal to the sum of absolute diagonal entries. -/
theorem energy_of_decomp (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (U : Matrix ι ι ℝ) (d : ι→ℝ) (hU : Orthogonal U)
    (he : A=U*Matrix.diagonal d*Uᵀ) : energy A hA=∑ i,|d i| := by
  apply le_antisymm
  · apply energy_le_of_tests
    intro Q hQ
    rw [he,pair_conjugate,pair_diagonal]
    apply Finset.sum_le_sum
    intro i hi
    have hh := conjugate_diag_abs_le hQ hU i
    calc
      _ ≤ |(Uᵀ*Q*U) i i*d i| := le_abs_self _
      _ = |(Uᵀ*Q*U) i i| * |d i| := abs_mul _ _
      _ ≤ 1*|d i| := mul_le_mul_of_nonneg_right hh (abs_nonneg _)
      _ = _ := one_mul _
  · let D := Matrix.diagonal (fun i => signed (d i))
    have hd : Orthogonal D := diagonal_orthogonal _ (fun i => signed_sq _)
    let Q := U*D*Uᵀ
    have hQ : Orthogonal Q := orthogonal_mul (orthogonal_mul hU hd) (orthogonal_transpose hU)
    have hdiag : Uᵀ*Q*U=D := by
      unfold Q
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ,hU.1,Matrix.one_mul,
        Matrix.mul_assoc D,hU.1,Matrix.mul_one]
    have h := ortho_pair_le_energy A hA Q hQ
    have hpair : pair Q A=∑ i,|d i| := by rw [he,pair_conjugate,hdiag,pair_diagonal]; simp [D,signed_mul]
    rwa [hpair] at h

theorem reindex_orthogonal {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : κ≃ι) {U : Matrix ι ι ℝ} (hU : Orthogonal U) :
    Orthogonal (U.submatrix e e) := by
  constructor
  · change (Uᵀ).submatrix e e * U.submatrix e e=1
    rw [Matrix.submatrix_mul_equiv,hU.1,Matrix.submatrix_one_equiv]
  · change U.submatrix e e * (Uᵀ).submatrix e e=1
    rw [Matrix.submatrix_mul_equiv,hU.2,Matrix.submatrix_one_equiv]

/-- Energy is invariant under relabeling the vertices. -/
theorem energy_reindex {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : κ≃ι) (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    energy (A.submatrix e e) (hermitian_submatrix hA e)=energy A hA := by
  obtain ⟨U,hU,he⟩ := spectral_decomp A hA
  have hd : (Matrix.diagonal hA.eigenvalues).submatrix e e=
      Matrix.diagonal (fun i => hA.eigenvalues (e i)) := by
    ext i j
    by_cases hij : i=j
    · subst j; simp
    · have hne : e i≠e j := fun h => hij (e.injective h)
      simp [Matrix.submatrix_apply,Matrix.diagonal_apply,hij,hne]
  have hde : A.submatrix e e=
      (U.submatrix e e)*Matrix.diagonal (fun i => hA.eigenvalues (e i))*(U.submatrix e e)ᵀ := by
    change A.submatrix e e=U.submatrix e e * Matrix.diagonal (fun i => hA.eigenvalues (e i)) * (Uᵀ).submatrix e e
    rw [← hd,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,← he]
  rw [energy_of_decomp _ _ _ _ (reindex_orthogonal e hU) hde]
  unfold energy
  exact Equiv.sum_comp e (fun i => |hA.eigenvalues i|)

section Blocks
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {β : σ→Type*} [∀ i,Fintype (β i)] [∀ i,DecidableEq (β i)]

def subBlock (A : Matrix (Sigma β) (Sigma β) ℝ) (i : σ) :
    Matrix (β i) (β i) ℝ := A.submatrix (Sigma.mk i) (Sigma.mk i)

theorem subBlock_hermitian {A : Matrix (Sigma β) (Sigma β) ℝ}
    (hA : A.IsHermitian) (i : σ) : (subBlock A i).IsHermitian :=
  hermitian_submatrix hA _

theorem block_hermitian (A : ∀ i,Matrix (β i) (β i) ℝ)
    (hA : ∀ i,(A i).IsHermitian) : (Matrix.blockDiagonal' A).IsHermitian := by
  apply hermitian_of_transpose
  rw [Matrix.blockDiagonal'_transpose]
  congr 1
  funext i
  exact hermitian_transpose (hA i)

theorem block_orthogonal (Q : ∀ i,Matrix (β i) (β i) ℝ)
    (hQ : ∀ i,Orthogonal (Q i)) : Orthogonal (Matrix.blockDiagonal' Q) := by
  constructor
  · rw [Matrix.blockDiagonal'_transpose,← Matrix.blockDiagonal'_mul]
    have he : (fun i => (Q i)ᵀ*Q i)=(1 : ∀ i,Matrix (β i) (β i) ℝ) := by
      funext i; exact (hQ i).1
    rw [he,Matrix.blockDiagonal'_one]
  · rw [Matrix.blockDiagonal'_transpose,← Matrix.blockDiagonal'_mul]
    have he : (fun i => Q i*(Q i)ᵀ)=(1 : ∀ i,Matrix (β i) (β i) ℝ) := by
      funext i; exact (hQ i).2
    rw [he,Matrix.blockDiagonal'_one]

/-- Exact additivity for a block diagonal sum, derived from actual
orthogonal diagonalizations of every block. -/
theorem energy_blockDiagonal (A : ∀ i,Matrix (β i) (β i) ℝ)
    (hA : ∀ i,(A i).IsHermitian) :
    energy (Matrix.blockDiagonal' A) (block_hermitian A hA)=
      ∑ i,energy (A i) (hA i) := by
  choose U hU hde using fun i => spectral_decomp (A i) (hA i)
  let d : Sigma β→ℝ := fun z => (hA z.1).eigenvalues z.2
  have he : Matrix.blockDiagonal' A=Matrix.blockDiagonal' U*
      Matrix.diagonal d*(Matrix.blockDiagonal' U)ᵀ := by
    have hdd : Matrix.diagonal d=Matrix.blockDiagonal' (fun i => Matrix.diagonal (hA i).eigenvalues) :=
      (Matrix.blockDiagonal'_diagonal (fun i => (hA i).eigenvalues)).symm
    rw [hdd,Matrix.blockDiagonal'_transpose,
      ← Matrix.blockDiagonal'_mul,← Matrix.blockDiagonal'_mul]
    congr 1
    funext i
    exact hde i
  rw [energy_of_decomp _ _ _ _ (block_orthogonal U hU) he]
  simp [d,energy,Fintype.sum_sigma]

/-- Trace against a block diagonal test only uses the matching
principal diagonal blocks of the actual matrix A. -/
theorem pair_block (Q : ∀ i,Matrix (β i) (β i) ℝ)
    (A : Matrix (Sigma β) (Sigma β) ℝ) :
    pair (Matrix.blockDiagonal' Q) A=∑ i,pair (Q i) (subBlock A i) := by
  simp only [pair_eq_sum,Fintype.sum_sigma]
  -- reorder the outer sum over block and each row; sum over other blocks vanishes
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_eq_single i]
  · simp [Matrix.blockDiagonal'_apply_eq,subBlock]
  · intro j hj hji
    simp [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hji)]
  · simp

/-- Pinching lower bound, proved directly by assembling maximizing
orthogonal tests on all diagonal blocks. Off-diagonal entries may
be arbitrary, so linking the cycle pairs cannot undo their gain. -/
theorem energy_pinching_lower (A : Matrix (Sigma β) (Sigma β) ℝ)
    (hA : A.IsHermitian) :
    (∑ i,energy (subBlock A i) (subBlock_hermitian hA i))≤energy A hA := by
  choose Q hQ he using fun i => energy_attained (subBlock A i) (subBlock_hermitian hA i)
  have h := ortho_pair_le_energy A hA (Matrix.blockDiagonal' Q) (block_orthogonal Q hQ)
  rw [pair_block] at h
  simpa only [he] using h

theorem energy_congr {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A B : Matrix κ κ ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A=B) :
    energy A hA=energy B hB := by subst B; rfl

theorem energy_blocks_of_eq (A : Matrix (Sigma β) (Sigma β) ℝ)
    (hA : A.IsHermitian)
    (he : A=Matrix.blockDiagonal' (subBlock A)) :
    energy A hA=∑ i,energy (subBlock A i) (subBlock_hermitian hA i) := by
  exact (energy_congr hA (block_hermitian _ (subBlock_hermitian hA)) he).trans
    (energy_blockDiagonal (subBlock A) (subBlock_hermitian hA))

end Blocks

#print axioms energy_of_decomp
#print axioms energy_reindex
#print axioms energy_blockDiagonal
#print axioms energy_pinching_lower
end
end ACH
