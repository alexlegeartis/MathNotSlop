import Geometry

noncomputable section
open scoped BigOperators
open Matrix Finset
namespace Lassak

/-- Submatrix after deleting row and column zero, with the original order. -/
def minorZero {n:ℕ}(M:Matrix (Fin (n+1)) (Fin (n+1)) ℝ):Matrix (Fin n) (Fin n) ℝ :=
  M.submatrix Fin.succ Fin.succ

lemma det_head_col {n:ℕ}(M:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hz:∀ i:Fin n,M i.succ 0=0):
    M.det=M 0 0*(minorZero M).det:=by
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  simp [hz,minorZero]

lemma det_head_row {n:ℕ}(M:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hz:∀ i:Fin n,M 0 i.succ=0):
    M.det=M 0 0*(minorZero M).det:=by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  simp [hz,minorZero]

/-- Difference every successive homogeneous row against its predecessor. -/
def diffHom {n:ℕ}(v:Vertices n):Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of (fun i j=>Fin.cases (hom v 0 j) (fun k=>hom v k.succ j-hom v k.castSucc j) i)

lemma diffHom_det {n:ℕ}(v:Vertices n):(diffHom v).det=(hom v).det:=by
  symm
  apply Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _=>1)
  · intro j; rfl
  · intro i j
    change hom v i.succ j=hom v i.succ j-hom v i.castSucc j+1*hom v i.castSucc j
    ring

def edgeMatrix {n:ℕ}(G:Gauge n)(v:Vertices n):Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of (fun i j=>Fin.cases (ell G v i) (fun k=>edge v i k) j)

lemma edgeMatrix_det {n:ℕ}(hn:0<n){G:Gauge n}{v:Vertices n}(hv:Maximal G v):
    (edgeMatrix G v).det=(∏ i,ell G v i)*(hom (normEdges G v)).det:=by
  have he:edgeMatrix G v= Matrix.of (fun i j=>ell G v i*hom (normEdges G v) i j):=by
    ext i j
    refine Fin.cases ?_ (fun k=>?_) j
    · simp [edgeMatrix]
    · change edge v i k=ell G v i*((ell G v i)⁻¹*edge v i k)
      rw [←mul_assoc,mul_inv_cancel₀ (ell_pos hn hv i).ne',one_mul]
  rw [he,Matrix.det_mul_column]

def rowSum {n:ℕ}(M:Matrix (Fin (n+1)) (Fin (n+1)) ℝ) : Fin (n+1)→ℝ :=
  fun k=>∑ i,M i k

lemma rowSum_det {n:ℕ}(M:Matrix (Fin (n+1)) (Fin (n+1)) ℝ):
    (M.updateRow 0 (rowSum M)).det=M.det:=by
  have H:=Matrix.det_updateRow_sum M 0 (fun _=>1)
  have he : rowSum M = ∑ i : Fin (n+1), M i := by
    funext k
    change (∑ i, M i k) = (∑ i : Fin (n+1), (fun j : Fin (n+1) => M i j)) k
    rw [Finset.sum_apply]
  rw [he]
  simpa using H

lemma update_edge_row_zero {n:ℕ}(G:Gauge n)(v:Vertices n)(j:Fin n):
    ((edgeMatrix G v).updateRow 0 (rowSum (edgeMatrix G v))) 0 j.succ=0:=by
  simp only [Matrix.updateRow_self,rowSum,Finset.sum_apply]
  change ∑ i,edge v i j=0
  exact edges_sum v j

lemma update_edge_head {n:ℕ}(G:Gauge n)(v:Vertices n):
    ((edgeMatrix G v).updateRow 0 (rowSum (edgeMatrix G v))) 0 0=perimeter G v:=by
  simp [Matrix.updateRow_self,rowSum,Finset.sum_apply,edgeMatrix,perimeter]

lemma update_edge_minor {n:ℕ}(G:Gauge n)(v:Vertices n):
    minorZero ((edgeMatrix G v).updateRow 0 (rowSum (edgeMatrix G v)))=minorZero (diffHom v):=by
  ext i j
  simp [minorZero,Matrix.submatrix,Matrix.updateRow_ne (Fin.succ_ne_zero i),edgeMatrix,diffHom,edge,Pi.sub_apply]

lemma diffHom_zero {n:ℕ}(v:Vertices n)(i:Fin n):diffHom v i.succ 0=0:=by
  simp [diffHom]

lemma diffHom_head {n:ℕ}(v:Vertices n):diffHom v 0 0=1:=rfl

/-- Exact homogeneous determinant identity for all dimensions, without
cofactor signs. Replace the first (closing) edge row by the sum of rows. -/
theorem signed_identity {n:ℕ}(hn:0<n){G:Gauge n}{v:Vertices n}(hv:Maximal G v):
    (∏ i,ell G v i)*(hom (normEdges G v)).det=perimeter G v*(hom v).det:=by
  rw [←edgeMatrix_det hn hv,←rowSum_det (edgeMatrix G v)]
  rw [det_head_row _ (update_edge_row_zero G v),update_edge_head,update_edge_minor]
  have H : (minorZero (diffHom v)).det=(hom v).det:=by
    rw [←diffHom_det v,det_head_col _ (diffHom_zero v),diffHom_head,one_mul]
  rw [H]

theorem volume_identity {n:ℕ}(hn:0<n){G:Gauge n}{v:Vertices n}(hv:Maximal G v):
    (∏ i,ell G v i)*volumeDet (normEdges G v)=perimeter G v*volumeDet v:=by
  have hp:0≤∏ i,ell G v i:=Finset.prod_nonneg fun i _=>(ell_pos hn hv i).le
  have hs:0≤perimeter G v:=Finset.sum_nonneg fun i _=>(ell_pos hn hv i).le
  have H:=congrArg abs (signed_identity hn hv)
  simpa [abs_mul,abs_of_nonneg hp,abs_of_nonneg hs,volumeDet] using H

theorem perimeter_le_prod {n:ℕ}(hn:0<n){G:Gauge n}{v:Vertices n}(hv:Maximal G v):
    perimeter G v≤∏ i,ell G v i:=by
  have hp:0<volumeDet v:=maximal_det_pos hv
  have hnorm:=hv.2 _ (normalized_in_ball hn hv)
  have hprod:0≤∏ i,ell G v i:=Finset.prod_nonneg fun i _=>(ell_pos hn hv i).le
  apply le_of_mul_le_mul_right _ hp
  rw [←volume_identity hn hv]
  exact mul_le_mul_of_nonneg_left hnorm hprod

#print axioms signed_identity
#print axioms perimeter_le_prod
end Lassak
