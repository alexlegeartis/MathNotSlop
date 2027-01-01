module
public import Base
@[expose] public section
open scoped Matrix BigOperators
open Matrix Finset
namespace TetraGeom

def Ortho (R : M) : Prop := Rᵀ*R=1
def Proper (R : M) : Prop := Ortho R ∧ R.det=1

theorem ortho_right {R : M} (h : Ortho R) : R*Rᵀ=1 := mul_eq_one_comm.mp h
theorem ortho_invVec {R : M} (h : Ortho R) (x : V) : Rᵀ *ᵥ (R *ᵥ x)=x := by
  rw [Matrix.mulVec_mulVec,h,Matrix.one_mulVec]
theorem ortho_inj {R : M} (h : Ortho R) : Function.Injective (fun x : V=>R *ᵥ x) := by
  intro x y he
  have hh := congrArg (fun z=>Rᵀ *ᵥ z) he
  simpa [ortho_invVec h] using hh
theorem ortho_det {R : M} (h : Ortho R) : R.det=1 ∨ R.det= -1 := by
  have hh := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at hh
  have hz : (R.det-1)*(R.det+1)=0 := by nlinarith
  rcases mul_eq_zero.mp hz with hz|hz
  · left; linarith
  · right; linarith

noncomputable def support (P Q : Tet) (R : M) (i : Fin 4) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 4=>dot (P.normal i) (R *ᵥ Q.vertex j))

theorem support_ge (P Q : Tet) (R : M) (i j : Fin 4) :
    dot (P.normal i) (R *ᵥ Q.vertex j)≤support P Q R i := by
  unfold support
  exact Finset.le_sup' (fun j : Fin 4=>dot (P.normal i) (R *ᵥ Q.vertex j)) (mem_univ j)
theorem support_le (P Q : Tet) (R : M) (i : Fin 4) (r : ℝ)
    (h : ∀ j,dot (P.normal i) (R *ᵥ Q.vertex j)≤r) :
    support P Q R i≤r := Finset.sup'_le _ _ (fun j _=>h j)
theorem support_attain (P Q : Tet) (R : M) (i : Fin 4) :
    ∃ j : Fin 4,support P Q R i=dot (P.normal i) (R *ᵥ Q.vertex j) := by
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' (s:=Finset.univ) Finset.univ_nonempty
    (fun j : Fin 4=>dot (P.normal i) (R *ᵥ Q.vertex j))
  exact ⟨j,hj⟩

noncomputable def energy (P Q : Tet) (R : M) : ℝ := ∑ i,support P Q R i

theorem support_nonneg (P Q : Tet) (R : M) (i : Fin 4) : 0≤support P Q R i := by
  have h := support_ge P Q R i 0
  simpa [Matrix.mulVec_zero,dot_zero] using h

theorem support_fit_iff (P Q : Tet) (R : M) (t : V) :
    vertexFit P Q R t ↔ ∀ i,support P Q R i+dot (P.normal i) t≤bound i := by
  constructor
  · intro h i
    obtain ⟨j,hj⟩ := support_attain P Q R i
    rw [hj,←dot_add]
    exact (hull_ineq P _).mp (h j) i
  · intro h j
    rw [hull_ineq]
    intro i
    rw [dot_add]
    linarith [support_ge P Q R i j,h i]

/-- Translation is possible if and only if the scalar support sum is at most
one, in the unnormalized barycentric normals. -/
theorem eliminate_translation (P Q : Tet) (R : M) :
    (∃ t,setFit P Q R t) ↔ energy P Q R≤1 := by
  constructor
  · rintro ⟨t,ht⟩
    have hh := Finset.sum_le_sum (s:=Finset.univ)
      (fun i _=>(support_fit_iff P Q R t).mp ((fit_vertices P Q R t).mp ht) i)
    rw [Finset.sum_add_distrib,sum_normals,add_zero,bound_sum] at hh
    exact hh
  · intro h
    let x : V := fun j=>support P Q R j.succ
    let t := P.B *ᵥ x
    refine ⟨t,(fit_vertices P Q R t).mpr ((support_fit_iff P Q R t).mpr ?_)⟩
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · rw [normal_zero_dot]
      change support P Q R 0 + ∑ j : Fin 3,(P.L *ᵥ (P.B *ᵥ x)) j≤1
      rw [P.LBx]
      rw [energy,Fin.sum_univ_succ] at h
      exact h
    · rw [normal_succ_dot]
      change support P Q R j.succ+ -(P.L *ᵥ (P.B *ᵥ x)) j≤0
      rw [P.LBx]
      change support P Q R j.succ+ -support P Q R j.succ≤0
      linarith

theorem energy_positive (P Q : Tet) (R : M) (hR : Ortho R) :
    0<energy P Q R := by
  by_contra! h
  have hz (i : Fin 4) : support P Q R i=0 := by
    have hi := Finset.single_le_sum (f:=fun i=>support P Q R i)
      (fun j _=>support_nonneg P Q R j) (mem_univ i)
    exact le_antisymm (hi.trans h) (support_nonneg P Q R i)
  let x := R *ᵥ Q.vertex 1
  have hcoord (i : Fin 4) : dot (P.normal i) x≤0 := by rw [←hz i]; exact support_ge P Q R i 1
  have hnon (i : Fin 3) : 0≤(P.L *ᵥ x) i := by
    have hh := hcoord i.succ
    rw [normal_succ_dot] at hh
    linarith
  have hsum : ∑ i : Fin 3,(P.L *ᵥ x) i≤0 := by
    have hh := hcoord 0
    rwa [normal_zero_dot] at hh
  have hzero : P.L *ᵥ x=0 := by
    funext j
    exact le_antisymm ((Finset.single_le_sum (s:=Finset.univ) (fun i _=>hnon i) (mem_univ j)).trans hsum) (hnon j)
  have he := P.BLx x
  rw [hzero,Matrix.mulVec_zero] at he
  have hx : Q.vertex 1=0 := ortho_inj hR (by simpa [x,Matrix.mulVec_zero] using he.symm)
  exact (by decide : (1:Fin 4)≠0) (vertex_inj Q (hx.trans (Q.vertex_zero).symm))

theorem energy_max_tuple (P Q : Tet) (R : M) :
    energy P Q R≤1 ↔ ∀ J : Fin 4→Fin 4,
      (∑ i,dot (P.normal i) (R *ᵥ Q.vertex (J i)))≤1 := by
  constructor
  · intro h J
    exact (Finset.sum_le_sum (fun i _=>support_ge P Q R i (J i))).trans h
  · intro h
    choose J hJ using support_attain P Q R
    unfold energy
    simp_rw [hJ]
    exact h J

theorem translation_all_contact (P Q : Tet) (R : M) (h : energy P Q R=1) :
    ∃ t, ∀ i,support P Q R i+dot (P.normal i) t=bound i := by
  let x : V := fun j=>support P Q R j.succ
  refine ⟨P.B *ᵥ x,?_⟩
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · rw [normal_zero_dot,P.LBx]
    change support P Q R 0 + ∑ j : Fin 3,x j=1
    rw [energy,Fin.sum_univ_succ] at h
    exact h
  · rw [normal_succ_dot,P.LBx]
    change support P Q R j.succ + -support P Q R j.succ=0
    ring

#print axioms TetraGeom.eliminate_translation
#print axioms TetraGeom.energy_positive
#print axioms TetraGeom.translation_all_contact
end TetraGeom
