import Blocks
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

open Matrix BigOperators
namespace ACH
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem psd_energy_trace (P : Matrix ι ι ℝ) (hP : P.PosSemidef) :
    energy P hP.1=P.trace := by
  rw [hP.1.trace_eq_sum_eigenvalues]
  simp [energy,abs_of_nonneg,hP.eigenvalues_nonneg]

/-- A real polar decomposition gives the trace of the positive factor
as the actual symmetric matrix's eigenvalue energy. This is proved
by the checked optimal trace-test theorem, not assumed as a norm law. -/
theorem energy_polar_trace (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (Q P : Matrix ι ι ℝ) (hQ : Orthogonal Q) (hP : P.PosSemidef)
    (he : A=Q*P) : energy A hA=P.trace := by
  apply le_antisymm
  · obtain ⟨R,hR,hr⟩ := energy_attained A hA
    have hpair : pair R A=pair (Qᵀ*R) P := by
      rw [he]
      unfold pair
      rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
    rw [← hr,hpair,← psd_energy_trace P hP]
    exact ortho_pair_le_energy P hP.1 _ (orthogonal_mul (orthogonal_transpose hQ) hR)
  · have h := ortho_pair_le_energy A hA Q hQ
    have hp : pair Q A=P.trace := by
      rw [he]
      unfold pair
      rw [← Matrix.mul_assoc,hQ.1,Matrix.one_mul]
    rwa [hp] at h

abbrev C3 := Fin 3
abbrev Cyc := Sum C3 C3

/-- The paper's six-cycle bipartite block B=I+P (three-cycle P). -/
def B3 : Matrix C3 C3 ℝ := fun i j =>
  if j.val=i.val ∨ j.val=(i.val+1)%3 then 1 else 0

def J3 : Matrix C3 C3 ℝ := fun _ _ => 1

def S3 : Matrix C3 C3 ℝ := fun i j => if i.val=j.val then 4/3 else 1/3

def U3 : Matrix C3 C3 ℝ := fun i j => B3 i j-1/3

theorem B3_gram : B3ᵀ*B3=1+J3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [B3,J3,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

theorem S3_square : S3*S3=1+J3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [S3,J3,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

theorem U3_orthogonal : Orthogonal U3 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [U3,B3,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

theorem B3_polar : U3*S3=B3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [U3,B3,S3,Matrix.mul_apply,Fin.sum_univ_succ]

theorem B3_polar_transpose : U3ᵀ*S3=B3ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [U3,B3,S3,Matrix.mul_apply,Fin.sum_univ_succ]

theorem S3_trace : S3.trace=4 := by
  norm_num [Matrix.trace,S3,Fin.sum_univ_succ]

/-- Off-diagonal block embedding for a bipartite adjacency matrix. -/
def offdiag {κ : Type*} (B : Matrix κ κ ℝ) : Matrix (κ⊕κ) (κ⊕κ) ℝ :=
  Matrix.fromBlocks 0 B Bᵀ 0

theorem offdiag_hermitian {κ : Type*} [Fintype κ] [DecidableEq κ] (B : Matrix κ κ ℝ) : (offdiag B).IsHermitian := by
  apply hermitian_of_transpose
  simp [offdiag,Matrix.fromBlocks_transpose]

theorem offdiag_orthogonal {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : Matrix κ κ ℝ} (hU : Orthogonal U) : Orthogonal (offdiag U) := by
  have ht : (offdiag U)ᵀ=offdiag U := hermitian_transpose (offdiag_hermitian U)
  have he : offdiag U*offdiag U=1 := by
    simp [offdiag,Matrix.fromBlocks_multiply,hU.1,hU.2,Matrix.fromBlocks_one]
  constructor <;> rw [ht,he]

theorem offdiag_pair {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Q B : Matrix κ κ ℝ) :
    pair (offdiag Q) (offdiag B)=2*pair Q B := by
  simp only [pair_eq_sum,offdiag,Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply,zero_mul,Finset.sum_const_zero,zero_add,add_zero,
    Matrix.transpose_apply]
  rw [Finset.sum_comm (f:=fun i j => Q j i*B j i)]
  ring

def cycleA : Matrix Cyc Cyc ℝ := offdiag B3
def cycleQ : Matrix Cyc Cyc ℝ := offdiag U3
def cycleP : Matrix Cyc Cyc ℝ := Matrix.fromBlocks S3 0 0 S3

theorem cycleP_pos : cycleP.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply hermitian_of_transpose
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      fin_cases i <;> fin_cases j <;>
      norm_num [cycleP,S3,Matrix.fromBlocks]
  · intro v
    simp only [star_trivial,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,
      Fin.sum_univ_succ,Fin.sum_univ_zero,cycleP,Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply,zero_mul,add_zero,zero_add,S3]
    norm_num
    nlinarith [sq_nonneg (v (Sum.inl 0)),sq_nonneg (v (Sum.inl 1)),
      sq_nonneg (v (Sum.inl 2)),sq_nonneg (v (Sum.inr 0)),
      sq_nonneg (v (Sum.inr 1)),sq_nonneg (v (Sum.inr 2)),
      sq_nonneg (v (Sum.inl 0)+v (Sum.inl 1)+v (Sum.inl 2)),
      sq_nonneg (v (Sum.inr 0)+v (Sum.inr 1)+v (Sum.inr 2))]

theorem cycleP_trace : cycleP.trace=8 := by
  norm_num [cycleP,Matrix.trace,Fintype.sum_sum_type,Fin.sum_univ_succ,S3]

theorem cycle_polar : cycleA=cycleQ*cycleP := by
  simp [cycleA,cycleQ,cycleP,offdiag,Matrix.fromBlocks_multiply,B3_polar,
    B3_polar_transpose]

/-- Exact six-cycle energy, computed from the explicit polar factor.
This is equivalent to the paper's 2,1,1,-1,-1,-2 spectral calculation. -/
theorem cycle_energy : energy cycleA (offdiag_hermitian B3)=8 := by
  exact (energy_polar_trace cycleA (offdiag_hermitian B3) cycleQ cycleP
    (offdiag_orthogonal U3_orthogonal) cycleP_pos cycle_polar).trans cycleP_trace

/-- Pair of cycles with a single bridge from left vertex 0 of first
cycle to right vertex 0 of second. Grouping by bipartition gives M. -/
def E00 : Matrix C3 C3 ℝ := fun i j => if i.val=0 ∧ j.val=0 then 1 else 0
def pairB : Matrix Cyc Cyc ℝ := Matrix.fromBlocks B3 E00 0 B3
def pairQ0 : Matrix Cyc Cyc ℝ := Matrix.fromBlocks U3 0 0 U3

theorem pairQ0_orthogonal : Orthogonal pairQ0 := by
  constructor <;> simp [pairQ0,Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply,
    U3_orthogonal.1,U3_orthogonal.2,Matrix.fromBlocks_one]

def Xvec : Cyc→ℝ
  | Sum.inl i => U3 0 i
  | Sum.inr _ => 0
def Yvec : Cyc→ℝ
  | Sum.inl _ => 0
  | Sum.inr j => if j.val=0 then 1 else 0

/-- Exact plane rotation, identity on the orthogonal complement.
The two unit vectors are the paper's x=Uᵀe0 and y=e0 in disjoint
blocks. The cos/sin arguments only need c²+s²=1. -/
def cycIndex : Cyc→ℕ
  | Sum.inl i => i.val
  | Sum.inr j => 3+j.val

def rot (c s : ℝ) : Matrix Cyc Cyc ℝ :=
  fun i j => (if cycIndex i=cycIndex j then 1 else 0) +
    (c-1)*(Xvec i*Xvec j+Yvec i*Yvec j)+
    s*(Xvec i*Yvec j-Yvec i*Xvec j)

theorem cycIndex_injective : Function.Injective cycIndex := by
  intro x y he
  rcases x with x|x <;> rcases y with y|y <;> simp only [cycIndex] at he
  · exact congrArg Sum.inl (Fin.ext he)
  · have hx := x.isLt; omega
  · have hy := y.isLt; omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

theorem cyc_one_apply (i j : Cyc) : (1 : Matrix Cyc Cyc ℝ) i j =
    if cycIndex i=cycIndex j then 1 else 0 := by
  rw [Matrix.one_apply]
  by_cases h : i=j
  · subst j; simp
  · have h' : cycIndex i≠cycIndex j := fun he => h (cycIndex_injective he)
    simp [h,h']

set_option maxHeartbeats 1500000 in
theorem rot_orthogonal (c s : ℝ) (h : c^2+s^2=1) :
    Orthogonal (rot c s) := by
  constructor <;> ext i j <;> rw [cyc_one_apply] <;> rcases i with i|i <;> rcases j with j|j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [rot,cycIndex,Xvec,Yvec,U3,B3,Matrix.mul_apply,Fintype.sum_sum_type,
      Fin.sum_univ_succ] <;> nlinarith [h]

set_option maxHeartbeats 1500000 in
theorem rotation_trace (c s : ℝ) :
    pair (pairQ0*rot c s) pairB=16/3+(8/3)*c+s := by
  rw [pair_eq_sum]
  simp only [Fintype.sum_sum_type,Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num [pairQ0,rot,cycIndex,Xvec,Yvec,U3,B3,pairB,E00,Matrix.mul_apply,
    Fintype.sum_sum_type,Fin.sum_univ_succ,Matrix.fromBlocks]
  ring

def gamma : ℝ := (Real.sqrt 73-8)/3

def bestC : ℝ := 8/Real.sqrt 73
def bestS : ℝ := 3/Real.sqrt 73

theorem best_rotation_norm : bestC^2+bestS^2=1 := by
  have hpos : 0<Real.sqrt (73:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsq := Real.sq_sqrt (show (0:ℝ)≤73 by norm_num)
  unfold bestC bestS
  field_simp
  nlinarith

theorem best_rotation_trace :
    16/3+(8/3)*bestC+bestS=8+gamma := by
  have hpos : 0<Real.sqrt (73:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsq := Real.sq_sqrt (show (0:ℝ)≤73 by norm_num)
  unfold bestC bestS gamma
  field_simp
  nlinarith

def pairedA : Matrix (Cyc⊕Cyc) (Cyc⊕Cyc) ℝ := offdiag pairB

/-- Actual energy of the two bridged cycles is at least 16+2γ,
using the explicit orthogonal trace test rather than assuming
an SVD/optimization result for this specific graph. -/
theorem paired_energy_lower :
    16+2*gamma≤energy pairedA (offdiag_hermitian pairB) := by
  let Q := pairQ0*rot bestC bestS
  have hQ : Orthogonal Q := orthogonal_mul pairQ0_orthogonal
    (rot_orthogonal _ _ best_rotation_norm)
  have h := ortho_pair_le_energy pairedA (offdiag_hermitian pairB)
    (offdiag Q) (offdiag_orthogonal hQ)
  change pair (offdiag Q) (offdiag pairB)≤_ at h
  rw [offdiag_pair] at h
  have he : pair Q pairB=8+gamma := (rotation_trace _ _).trans best_rotation_trace
  rw [he] at h
  linarith

#print axioms B3_polar
#print axioms cycle_energy
#print axioms rot_orthogonal
#print axioms rotation_trace
#print axioms paired_energy_lower
end
end ACH
