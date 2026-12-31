import Geometry
namespace BBN
open Matrix Finset
open scoped RealInnerProductSpace BigOperators

noncomputable def affMatrix {d : Nat} (p : Fin (d+1)→ED d) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
    fun i j=>Fin.cases 1 (fun i=>p j i) i

noncomputable def edgeMatrix {d : Nat} (p : Fin (d+1)→ED d) : Matrix (Fin d) (Fin d) ℝ :=
    fun i j=>edges p j i

noncomputable def subCols (d : Nat) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
    fun i j=>Fin.cases (Fin.cases 1 (fun _=>-1) j)
      (fun i=>Fin.cases 0 (fun j=>if i=j then 1 else 0) j) i

theorem subCols_det (d : Nat) : (subCols d).det=1 := by
  classical
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  have h : (subCols d).submatrix Fin.succ Fin.succ = (1:Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    simp [subCols,Matrix.one_apply]
  simp [subCols,h]

theorem subCols_mul_zero {d : Nat} (M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (i : Fin (d+1)) :
    (M*subCols d) i 0=M i 0 := by
  simp [Matrix.mul_apply,subCols,Fin.sum_univ_succ]

theorem subCols_mul_succ {d : Nat} (M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)
    (i : Fin (d+1)) (j : Fin d) :
    (M*subCols d) i j.succ=M i j.succ-M i 0 := by
  classical
  simp [Matrix.mul_apply,subCols,Fin.sum_univ_succ,mul_ite]
  ring

theorem aff_det_eq_edge_det {d : Nat} (p : Fin (d+1)→ED d) :
    (affMatrix p).det=(edgeMatrix p).det := by
  let M := affMatrix p
  let B := M*subCols d
  have H : B.det=M.det := by rw [Matrix.det_mul,subCols_det,mul_one]
  rw [←H,Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  have h0 : B 0 0=1 := by unfold B M; simp [subCols_mul_zero,affMatrix]
  have hz (i : Fin d) : B 0 i.succ=0 := by unfold B M; simp [subCols_mul_succ,affMatrix]
  have hm : B.submatrix Fin.succ Fin.succ = edgeMatrix p := by
    ext i j
    simp [B,M,subCols_mul_succ,affMatrix,edgeMatrix,edges]
  simp [h0,hz,hm]

theorem gram_edgeMatrix {d : Nat} (p : Fin (d+1)→ED d) :
    Matrix.gram ℝ (edges p)=(edgeMatrix p)ᵀ*(edgeMatrix p) := by
  ext i j
  simp [Matrix.mul_apply,Matrix.transpose_apply,edgeMatrix,PiLp.inner_apply,mul_comm]

theorem rawVolume_affine {d : Nat} (p : Fin (d+1)→ED d) :
    rawVolume p=|(affMatrix p).det| := by
  unfold rawVolume
  rw [gram_edgeMatrix,Matrix.det_mul,Matrix.det_transpose,←pow_two,Real.sqrt_sq_eq_abs,
    aff_det_eq_edge_det]

theorem volume_affine {d : Nat} (p : Fin (d+1)→ED d) :
    volume p=|(affMatrix p).det|/(Nat.factorial d:ℝ) := by rw [volume,rawVolume_affine]

theorem volume_perm {d : Nat} (p : Fin (d+1)→ED d) (σ : Equiv.Perm (Fin (d+1))) :
    volume (p ∘ σ)=volume p := by
  have H : affMatrix (p ∘ σ)=(affMatrix p).submatrix id σ := by
    ext i j
    exact Fin.cases rfl (fun _=>rfl) i
  rw [volume_affine,volume_affine,H]
  change |((affMatrix p).submatrix (Equiv.refl _) σ).det|/_= _
  rw [Matrix.abs_det_submatrix_equiv_equiv]

theorem volume_repeat {d : Nat} (p : Fin (d+1)→ED d) (i j : Fin (d+1)) (hij : i≠j)
    (h : p i=p j) : volume p=0 := by
  rw [volume_affine]
  have hz : (affMatrix p).det=0 := Matrix.det_zero_of_column_eq (M:=affMatrix p) hij
    (by intro k; simp [affMatrix,h])
  simp [hz]

noncomputable def faceDet {d : Nat} (p : Fin d→ED d) : ℝ :=
    (Matrix.of fun i j=>p j i).det

theorem affine_boundary {d : Nat} (p : Fin (d+1)→ED d) :
    (affMatrix p).det=∑ i : Fin (d+1),(-1:ℝ)^(i:Nat)*faceDet (p ∘ i.succAbove) := by
  rw [Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [affMatrix,Fin.cases_zero,mul_one]
  congr 1

#print axioms volume_affine
#print axioms affine_boundary
end BBN
