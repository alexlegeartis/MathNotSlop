import Vectors
import Mathlib.LinearAlgebra.Matrix.Block
noncomputable section
open Set Finset Classical
open scoped BigOperators Matrix
namespace CMP

def rvec {n:ℕ} (x:QV n) : V n := fun i=>(x i:ℝ)

def rmat {m n:ℕ} (A:Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℝ :=
    fun i j=>(A i j:ℝ)

def left {m k:ℕ} (i:Fin m) : Fin (m+k) := ⟨i,by omega⟩

def right {m k:ℕ} (i:Fin m) : Fin (m+k) := ⟨(i:ℕ)+k,by omega⟩

def window {m k:ℕ} (i:Fin m) (j:Fin (m+k)) : Prop :=
    (i:ℕ)≤(j:ℕ) ∧ (j:ℕ)≤(i:ℕ)+k

def denom {m k:ℕ} (x:QV (m+k)) (i:Fin m) (j:Fin (m+k)) : ℚ :=
    ∏ l ∈ (Finset.univ.filter (fun l=>window i l ∧ l≠j)), (x j-x l)

/-- Unscaled divided-difference row, using the standard Lagrange denominator. -/
def dd0 {m k:ℕ} (x:QV (m+k)) : Matrix (Fin m) (Fin (m+k)) ℚ :=
    fun i j=>if window i j then 1/denom x i j else 0

def widths {m k:ℕ} (x:QV (m+k)) (i:Fin m) : ℚ :=
    x (right i)-x (left i)

def D {m k:ℕ} (x:QV (m+k)) : Matrix (Fin m) (Fin (m+k)) ℚ :=
    fun i j=>widths x i*dd0 x i j

lemma denom_ne_zero {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) (i:Fin m) (j:Fin (m+k)) :
    denom x i j≠0 := by
  unfold denom
  apply Finset.prod_ne_zero_iff.mpr
  intro l hl
  exact sub_ne_zero.mpr (hx.injective.ne (Ne.symm (Finset.mem_filter.mp hl).2.2))

lemma widths_pos {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) (hk:0<k) (i:Fin m) :
    0<widths x i := sub_pos.mpr (hx (by change (i:ℕ)<(i:ℕ)+k; omega))

lemma D_formula {m k:ℕ} (x:QV (m+k)) (i:Fin m) (j:Fin (m+k)) :
    D x i j=if window i j then (x (right i)-x (left i))/denom x i j else 0 := by
  by_cases h:window i j <;> simp [D,dd0,widths,h,div_eq_mul_inv]

lemma D_diag_ne_zero {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) (hk:0<k) (i:Fin m) :
    D x i (left i)≠0 := by
  have h:window i (left (k:=k) i) := by unfold window left; simp
  simp [D_formula,h]
  exact ⟨(widths_pos hx hk i).ne',denom_ne_zero hx i (left i)⟩

lemma D_zero_of_lt {m k:ℕ} (x:QV (m+k)) (i j:Fin m) (h:j < i) :
    D x i (left j)=0 := by
  have hh:¬window i (left (k:=k) j) := by
    unfold window left; simp only
    omega
  simp [D_formula,hh]

def M {m k:ℕ} (x:QV (m+k)) : Matrix (Fin m) (Fin m) ℚ :=
    fun i j=>D x i (left j)

lemma M_upper {m k:ℕ} (x:QV (m+k)) : (M x).IsUpperTriangular := by
  intro i j h
  exact D_zero_of_lt x i j h

lemma M_det_ne_zero {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) (hk:0<k) :
    (M x).det≠0 := by
  rw [Matrix.det_of_isUpperTriangular (M_upper x)]
  exact Finset.prod_ne_zero_iff.mpr (fun i _=>D_diag_ne_zero hx hk i)

def invT {m k:ℕ} (x:QV (m+k)) : Matrix (Fin m) (Fin m) ℚ :=
    (Matrix.transpose (M x))⁻¹

lemma invT_mul {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) (hk:0<k) :
    invT x*(Matrix.transpose (M x))=1 := by
  unfold invT
  apply Matrix.nonsing_inv_mul
  rw [Matrix.det_transpose]
  exact isUnit_iff_ne_zero.mpr (M_det_ne_zero hx hk)

def first {m k:ℕ} (v:V (m+k)) : V m :=
    fun i=>v (left i)

lemma continuous_first {m k:ℕ} : Continuous (first : V (m+k)→V m) := by
  unfold first
  fun_prop

lemma invT_left_inverse {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) (hk:0<k) (a:V m) :
    mv (rmat (invT x)) (first (k:=k) (tv (rmat (D x)) a))=a := by
  have h := invT_mul hx hk
  have hR : rmat (invT x)*rmat ((Matrix.transpose (M x)))=1 := by
    ext i j
    have hij := congrArg (fun B:Matrix (Fin m) (Fin m) ℚ=>B i j) h
    change (∑ l, (invT x i l)*((Matrix.transpose (M x)) l j))=(1:Matrix (Fin m) (Fin m) ℚ) i j at hij
    change (∑ l, ((invT x i l:ℚ):ℝ)*(((Matrix.transpose (M x)) l j:ℚ):ℝ))=(1:Matrix (Fin m) (Fin m) ℝ) i j
    by_cases hEq:i=j
    · subst j; simpa [Matrix.one_apply_eq] using congrArg (fun q:ℚ=>(q:ℝ)) hij
    · simpa [Matrix.one_apply_ne hEq] using congrArg (fun q:ℚ=>(q:ℝ)) hij
  have heq:first (k:=k) (tv (rmat (D x)) a) = (rmat ((Matrix.transpose (M x)))).mulVec a := by
    funext j; unfold first tv Matrix.mulVec dotProduct rmat M; rfl
  rw [heq]
  change (rmat (invT x)).mulVec ((rmat ((Matrix.transpose (M x)))).mulVec a)=a
  rw [Matrix.mulVec_mulVec,hR,Matrix.one_mulVec]

lemma tv_injective {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) (hk:0<k) :
    Function.Injective (tv (rmat (D x))) := by
  intro a b he
  have hh:=congrArg (fun c=>mv (rmat (invT x)) (first (k:=k) c)) he
  simpa only [invT_left_inverse hx hk] using hh

#print axioms M_det_ne_zero
#print axioms invT_left_inverse
end CMP
