import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open scoped BigOperators
open Matrix Finset
namespace Lassak

abbrev Vec (n:ℕ) := Fin n → ℝ
abbrev Vertices (n:ℕ) := Fin (n+1) → Vec n

/-- Only positivity and positive homogeneity are used. Includes all norms
and Minkowski gauges of convex bodies having the origin in their interior. -/
structure Gauge (n:ℕ) where
  length : Vec n → ℝ
  length_zero : length 0=0
  length_pos : ∀ x:Vec n,x≠0→0<length x
  length_smul : ∀ (t:ℝ),0≤t→∀ x:Vec n,length (t • x)=t*length x

def hom {n:ℕ} (v:Vertices n):Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of (fun i j=>Fin.cases 1 (fun k=>v i k) j)

def volumeDet {n:ℕ} (v:Vertices n):ℝ := |(hom v).det|

/-- The factor n! relating this determinant to simplex volume cancels in
maximality. All vertex tuples in the ball are compared. -/
def Maximal {n:ℕ} (G:Gauge n) (v:Vertices n):Prop :=
  (∀ i,G.length (v i)≤1) ∧ ∀ w:Vertices n,(∀ i,G.length (w i)≤1)→volumeDet w≤volumeDet v

def prev {n:ℕ} (i:Fin (n+1)):Fin (n+1) :=
  Fin.cases (Fin.last n) Fin.castSucc i

def edge {n:ℕ}(v:Vertices n)(i:Fin (n+1)):Vec n:=v i-v (prev i)
def ell {n:ℕ}(G:Gauge n)(v:Vertices n)(i:Fin (n+1)):ℝ:=G.length (edge v i)
def perimeter {n:ℕ}(G:Gauge n)(v:Vertices n):ℝ:=∑ i,ell G v i
def normEdges {n:ℕ}(G:Gauge n)(v:Vertices n):Vertices n :=
  fun i=>(ell G v i)⁻¹ • edge v i

@[simp] lemma prev_zero (n:ℕ):prev (0:Fin (n+1))=Fin.last n:=rfl
@[simp] lemma prev_succ {n:ℕ}(i:Fin n):prev i.succ=i.castSucc:=rfl
@[simp] lemma hom_zero {n:ℕ}(v:Vertices n)(i:Fin (n+1)):hom v i 0=1:=rfl
@[simp] lemma hom_succ {n:ℕ}(v:Vertices n)(i:Fin (n+1))(j:Fin n):
    hom v i j.succ=v i j:=rfl

lemma prev_ne {n:ℕ}(hn:0<n)(i:Fin (n+1)):prev i≠i:=by
  refine Fin.cases ?_ (fun j=>?_) i
  · intro h
    have hh:=congrArg Fin.val h
    simp at hh
    omega
  · intro h
    have hh:=congrArg Fin.val h
    simp at hh

lemma edges_sum {n:ℕ}(v:Vertices n)(k:Fin n):∑ i,edge v i k=0:=by
  simp only [edge,Pi.sub_apply,Finset.sum_sub_distrib]
  congr 1
  rw [Fin.sum_univ_succ (fun i=>v (prev i) k),Fin.sum_univ_castSucc (fun i=>v i k)]
  simp [add_comm]

lemma gauge_nonneg {n:ℕ}(G:Gauge n)(x:Vec n):0≤G.length x:=by
  by_cases hx:x=0
  · simp [hx,G.length_zero]
  · exact (G.length_pos x hx).le

lemma gauge_normalize {n:ℕ}(G:Gauge n){x:Vec n}(hx:x≠0):
    G.length ((G.length x)⁻¹ • x)=1:=by
  have hp:=G.length_pos x hx
  rw [G.length_smul _ (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne']

/-- The ordinary coordinate basis gives a nondegenerate simplex in the
unit gauge ball; no extra positive-volume premise in the main theorem. -/
def coord {n:ℕ}(i:Fin n):Vec n:=fun j=>if i=j then 1 else 0
lemma coord_ne_zero {n:ℕ}(i:Fin n):coord i≠0:=by
  intro h
  have hh:=congrFun h i
  simp [coord] at hh
def testSimplex {n:ℕ}(G:Gauge n):Vertices n :=
  fun i=>Fin.cases 0 (fun j=>(G.length (coord j))⁻¹ • coord j) i
lemma test_in_ball {n:ℕ}(G:Gauge n)(i:Fin (n+1)):G.length (testSimplex G i)≤1:=by
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [testSimplex,G.length_zero]
  · change G.length ((G.length (coord j))⁻¹ • coord j)≤1
    rw [gauge_normalize G (coord_ne_zero j)]

lemma test_det {n:ℕ}(G:Gauge n):(hom (testSimplex G)).det=∏ i:Fin n,(G.length (coord i))⁻¹:=by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  simp only [hom_zero,Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero,
    hom_succ]
  have hz (j:Fin n):hom (testSimplex G) 0 j.succ=0:=by rfl
  -- Submatrix after deleting row and column zero is diagonal.
  have hm: (hom (testSimplex G)).submatrix Fin.succ Fin.succ=
      Matrix.diagonal (fun i:Fin n=>(G.length (coord i))⁻¹):=by
    ext i j
    simp [hom_succ,Matrix.submatrix,testSimplex,coord,Matrix.diagonal,Pi.smul_apply,smul_eq_mul]
  simp [hm,Matrix.det_diagonal,testSimplex]

lemma maximal_det_pos {n:ℕ}{G:Gauge n}{v:Vertices n}(hv:Maximal G v):0<volumeDet v:=by
  have ht:0<volumeDet (testSimplex G):=by
    unfold volumeDet
    rw [test_det,abs_of_pos (Finset.prod_pos fun i _=>inv_pos.mpr (G.length_pos _ (coord_ne_zero i)))]
    exact Finset.prod_pos fun i _=>inv_pos.mpr (G.length_pos _ (coord_ne_zero i))
  exact ht.trans_le (hv.2 _ (test_in_ball G))

lemma maximal_distinct {n:ℕ}{G:Gauge n}{v:Vertices n}(hv:Maximal G v){i j:Fin (n+1)}(hne:i≠j):
    v i≠v j:=by
  intro he
  have hm:hom v i=hom v j:=by
    funext k
    refine Fin.cases ?_ (fun k=>?_) k
    · simp
    · simpa using congrFun he k
  have hd:=Matrix.det_zero_of_row_eq hne hm
  have hp:=maximal_det_pos hv
  simp [volumeDet,hd] at hp

lemma ell_pos {n:ℕ}(hn:0<n){G:Gauge n}{v:Vertices n}(hv:Maximal G v)(i:Fin (n+1)):
    0<ell G v i:=by
  unfold ell edge
  apply G.length_pos
  exact sub_ne_zero.mpr (maximal_distinct hv (prev_ne hn i).symm)

lemma normalized_in_ball {n:ℕ}(hn:0<n){G:Gauge n}{v:Vertices n}(hv:Maximal G v):
    ∀ i,G.length (normEdges G v i)≤1:=by
  intro i
  unfold normEdges ell edge
  rw [gauge_normalize G (sub_ne_zero.mpr (maximal_distinct hv (prev_ne hn i).symm))]

#print axioms maximal_det_pos
#print axioms normalized_in_ball
end Lassak
