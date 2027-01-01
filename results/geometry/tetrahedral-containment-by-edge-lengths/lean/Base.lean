module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
@[expose] public section
open scoped Matrix BigOperators
open Matrix Finset
namespace TetraGeom
abbrev V := Fin 3 → ℝ
abbrev M := Matrix (Fin 3) (Fin 3) ℝ
def dot (u v : V) : ℝ := ∑ i,u i*v i
def column (A : M) (j : Fin 3) : V := fun i=>A i j
def basisV (j : Fin 3) : V := Pi.single j 1

structure Tet where
  B : M
  nonsing : B.det≠0

noncomputable def Tet.L (P : Tet) : M := P.B⁻¹
theorem Tet.LB (P : Tet) : P.L*P.B=1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr P.nonsing)
theorem Tet.BL (P : Tet) : P.B*P.L=1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr P.nonsing)
theorem Tet.LBx (P : Tet) (x : V) : P.L *ᵥ (P.B *ᵥ x)=x := by
  rw [Matrix.mulVec_mulVec,P.LB,Matrix.one_mulVec]
theorem Tet.BLx (P : Tet) (x : V) : P.B *ᵥ (P.L *ᵥ x)=x := by
  rw [Matrix.mulVec_mulVec,P.BL,Matrix.one_mulVec]

def Tet.vertex (P : Tet) : Fin 4→V := Fin.cases 0 (column P.B)
@[simp] theorem Tet.vertex_zero (P : Tet) : P.vertex 0=0 := rfl
@[simp] theorem Tet.vertex_succ (P : Tet) (j : Fin 3) : P.vertex j.succ=column P.B j := rfl

theorem col_mulvec (A : M) (j : Fin 3) : A *ᵥ basisV j=column A j := by
  rw [basisV,Matrix.mulVec_single]
  ext i; simp [column]

theorem column_ne_zero (P : Tet) (i : Fin 3) : column P.B i≠0 := by
  intro h
  have hh := P.LBx (basisV i)
  rw [col_mulvec,h,Matrix.mulVec_zero] at hh
  have hh' := congrFun hh i
  simp [basisV] at hh'

theorem vertex_inj (P : Tet) : Function.Injective P.vertex := by
  intro i j
  refine Fin.cases ?_ (fun a=>?_) i
  · refine Fin.cases ?_ (fun b=>?_) j
    · intro _; rfl
    · intro h; exact False.elim (column_ne_zero P b (by simpa using h.symm))
  · refine Fin.cases ?_ (fun b=>?_) j
    · intro h; exact False.elim (column_ne_zero P a (by simpa using h))
    · intro h
      have h' : column P.B a=column P.B b := h
      rw [←col_mulvec,←col_mulvec] at h'
      have h'' := congrArg (fun x=>P.L *ᵥ x) h'
      rw [P.LBx,P.LBx] at h''
      have hab : a=b := by
        by_contra hn
        have hh := congrFun h'' a
        simp [basisV,Pi.single_apply,hn,Ne.symm hn] at hh
      subst b
      rfl

def simplex (x : V) : Prop := (∀ i,0≤x i) ∧ (∑ i,x i)≤1

def Tet.hull (P : Tet) : Set V := {x | ∃ y : V, simplex y ∧ P.B *ᵥ y=x}

theorem hull_coord (P : Tet) (x : V) : x∈P.hull ↔ simplex (P.L *ᵥ x) := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [P.LBx]
  · intro hx
    exact ⟨P.L *ᵥ x,hx,P.BLx x⟩

noncomputable def Tet.normal (P : Tet) : Fin 4→V :=
  Fin.cases (fun a=>∑ j : Fin 3,P.L j a) (fun i a=> -P.L i a)
def bound (i : Fin 4) : ℝ := Fin.cases 1 (fun _=>0) i

theorem normal_zero_apply (P : Tet) (a : Fin 3) :
    P.normal 0 a=∑ j : Fin 3,P.L j a := rfl
theorem normal_succ_apply (P : Tet) (i a : Fin 3) : P.normal i.succ a= -P.L i a := rfl

theorem normal_succ_dot (P : Tet) (i : Fin 3) (x : V) :
    dot (P.normal i.succ) x= -(P.L *ᵥ x) i := by
  simp [dot,Matrix.mulVec,dotProduct,normal_succ_apply,neg_mul,Finset.sum_neg_distrib]

theorem normal_zero_dot (P : Tet) (x : V) :
    dot (P.normal 0) x=∑ j : Fin 3,(P.L *ᵥ x) j := by
  simp [dot,Matrix.mulVec,dotProduct,normal_zero_apply,Finset.sum_mul]
  exact Finset.sum_comm

theorem sum_normals (P : Tet) (x : V) : ∑ i : Fin 4,dot (P.normal i) x=0 := by
  rw [Fin.sum_univ_succ,normal_zero_dot]
  simp [normal_succ_dot]

theorem bound_sum : ∑ i : Fin 4,bound i=1 := by
  rw [Fin.sum_univ_succ]
  simp [bound]

theorem hull_ineq (P : Tet) (x : V) :
    x∈P.hull ↔ ∀ i,dot (P.normal i) x≤bound i := by
  rw [hull_coord]
  constructor
  · intro hx i
    refine Fin.cases ?_ (fun j=>?_) i
    · exact normal_zero_dot P x ▸ hx.2
    · rw [normal_succ_dot]
      change -(P.L *ᵥ x) j≤0
      linarith [hx.1 j]
  · intro h
    refine ⟨fun i=>?_,?_⟩
    · have hi := h i.succ
      rw [normal_succ_dot] at hi
      change -(P.L *ᵥ x) i≤0 at hi
      linarith
    · have h0 := h 0
      rw [normal_zero_dot] at h0
      exact h0

theorem dot_add (u x y : V) : dot u (x+y)=dot u x+dot u y := by
  simp [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
theorem dot_sub (u x y : V) : dot u (x-y)=dot u x-dot u y := by
  simp [dot,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
theorem dot_zero (u : V) : dot u 0=0 := by simp [dot]
theorem dot_smul (u : V) (c : ℝ) (x : V) : dot u (c • x)=c*dot u x := by
  simp [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]
theorem dot_sum {ι : Type*} [Fintype ι] (u : V) (x : ι→V) :
    dot u (∑ j,x j)=∑ j,dot u (x j) := by
  simp [dot,Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_comm
theorem mulVec_sum {ι : Type*} [Fintype ι] (R : M) (x : ι→V) :
    R *ᵥ (∑ j,x j)=∑ j,R *ᵥ x j := by
  ext i
  simp [Matrix.mulVec,dotProduct,Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_comm

theorem vertex_mem_hull (P : Tet) (i : Fin 4) : P.vertex i∈P.hull := by
  refine Fin.cases ?_ (fun j=>?_) i
  · exact ⟨0,by simp [simplex],by simp⟩
  · refine ⟨basisV j,?_,col_mulvec _ _⟩
    constructor
    · intro a; by_cases h:a=j <;> simp [basisV,Pi.single_apply,h]
    · simp [basisV,Pi.single_apply,Finset.sum_ite_eq']

/-- Each point in the tetrahedral hull is a convex combination of the
four vertices, in the coordinates at the chosen origin. -/
theorem hull_combo (P : Tet) {x : V} (hx : x∈P.hull) :
    ∃ c : Fin 4→ℝ, (∀ i,0≤c i) ∧ ∑ i,c i=1 ∧ x=∑ i,c i • P.vertex i := by
  obtain ⟨y,hy,rfl⟩ := hx
  let c : Fin 4→ℝ := Fin.cases (1-∑ i,y i) y
  refine ⟨c,?_,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · exact sub_nonneg.mpr hy.2
    · exact hy.1 j
  · rw [Fin.sum_univ_succ]
    change 1-(∑ i,y i)+(∑ i,y i)=1
    ring
  · rw [Fin.sum_univ_succ]
    ext a
    simp [c,Matrix.mulVec,dotProduct,column,Finset.sum_apply,mul_comm]

def vertexFit (P Q : Tet) (R : M) (t : V) : Prop :=
  ∀ j,R *ᵥ Q.vertex j+t∈P.hull
def setFit (P Q : Tet) (R : M) (t : V) : Prop :=
  ∀ x∈Q.hull,R *ᵥ x+t∈P.hull

theorem fit_vertices (P Q : Tet) (R : M) (t : V) :
    setFit P Q R t ↔ vertexFit P Q R t := by
  constructor
  · intro h j; exact h _ (vertex_mem_hull Q j)
  · intro h x hx
    obtain ⟨c,hc,hs,rfl⟩ := hull_combo Q hx
    rw [hull_ineq]
    intro i
    have hh : ∀ j,dot (P.normal i) (R *ᵥ Q.vertex j+t)≤bound i :=
      fun j=>(hull_ineq P _).mp (h j) i
    have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>mul_le_mul_of_nonneg_left (hh j) (hc j))
    simp only [dot_add,mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hs,one_mul] at hsum
    rw [dot_add,mulVec_sum,dot_sum]
    simp_rw [Matrix.mulVec_smul,dot_smul]
    exact hsum

#print axioms TetraGeom.fit_vertices
#print axioms TetraGeom.vertex_inj
end TetraGeom
