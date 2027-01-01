import CoordsBase
import Mathlib.Tactic.Abel
namespace BMR
open Complex
noncomputable section
variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X]
    [IsScalarTower ℝ ℂ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (C : X ≃L[ℝ] ((E×F)×(E×F))) (D : E →L[ℝ] F)

def graphForm : Submodule ℝ X where
  carrier := {x | (C x).1.2 = D (C x).2.1 ∧ (C x).2.2 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    simp [map_add,hx.1,hx.2,hy.1,hy.2]
  smul_mem' := by
    intro a x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    simp [map_smul,hx.1,hx.2]

lemma graph_mem (x : X) : x∈graphForm C D ↔ (C x).1.2 = D (C x).2.1 ∧ (C x).2.2=0 := Iff.rfl

lemma graph_closed : IsClosed (graphForm C D : Set X) := by
  change IsClosed ({x : X | (C x).1.2 = D (C x).2.1 ∧ (C x).2.2 = 0})
  exact (isClosed_eq (by fun_prop : Continuous (fun x : X => (C x).1.2))
    (by fun_prop : Continuous (fun x : X => D (C x).2.1))).inter
    (isClosed_eq (by fun_prop : Continuous (fun x : X => (C x).2.2)) continuous_const)

lemma graph_sep (hI : ∀ x, C (I • x)=(-(C x).2,(C x).1)) (hD : Function.Injective D) :
    Separating (graphForm C D) := by
  intro x hx hi
  rw [graph_mem] at hx hi
  rw [hI] at hi
  have hf1 : (C x).1.2=0 := hi.2
  have hf2 : (C x).2.2=0 := hx.2
  have he2 : (C x).2.1=0 := hD (by rw [← hx.1,hf1,map_zero])
  have he1 : (C x).1.1=0 := hD (by simpa [hf2] using hi.1.symm)
  apply C.injective
  simp only [map_zero]
  exact Prod.ext (Prod.ext he1 hf1) (Prod.ext he2 hf2)

lemma graph_point (u v : E) :
    C.symm ((u,D v),(v,0)) ∈ graphForm C D := by
  rw [graph_mem,C.apply_symm_apply]
  exact ⟨rfl,rfl⟩

lemma graph_mix_iff (hI : ∀ x, C (I • x)=(-(C x).2,(C x).1)) (x : X) :
    x∈mix (graphForm C D) ↔ (C x).1.2 ∈ Set.range D ∧ (C x).2.2 ∈ Set.range D := by
  constructor
  · rintro ⟨u,hu,v,hv,rfl⟩
    rw [graph_mem] at hu hv
    rw [map_add,hI]
    exact ⟨⟨(C u).2.1,by simp [hu.1,hv.2]⟩,⟨(C v).2.1,by simp [hu.2,hv.1]⟩⟩
  · rintro ⟨⟨b,hb⟩,⟨c,hc⟩⟩
    let u := C.symm (((C x).1.1+c,D b),(b,0))
    let v := C.symm (((C x).2.1-b,D c),(c,0))
    refine ⟨u,graph_point C D _ _,v,graph_point C D _ _,C.injective ?_⟩
    rw [map_add,hI]
    simp [u,v,hb,hc,Prod.mk_add_mk,add_sub_cancel,add_comm]
    <;> abel

lemma graph_dense (hI : ∀ x, C (I • x)=(-(C x).2,(C x).1)) (hd : DenseRange D) :
    Dense (mix (graphForm C D)) := by
  let A : Set (E×F) := Set.univ ×ˢ Set.range D
  have hA : Dense A := dense_univ.prod hd
  have H := C.symm.surjective.denseRange.dense_image C.symm.continuous (hA.prod hA)
  refine H.mono ?_
  rintro x ⟨y,hy,rfl⟩
  rw [graph_mix_iff C D hI,C.apply_symm_apply]
  exact ⟨hy.1.2,hy.2.2⟩

lemma graph_weak (hI : ∀ x, C (I • x)=(-(C x).2,(C x).1))
    (hD : Function.Injective D) (hd : DenseRange D) : WeakRealForm (graphForm C D) :=
  ⟨graph_closed C D,graph_sep C D hI hD,graph_dense C D hI hd⟩

def graphIso : graphForm C D ≃L[ℝ] (E×E) where
  toLinearEquiv :=
    { toFun := fun x => ((C x).1.1,(C x).2.1)
      invFun := fun p => ⟨C.symm ((p.1,D p.2),(p.2,0)),graph_point C D _ _⟩
      left_inv := by
        intro x
        apply Subtype.ext
        apply C.injective
        rw [C.apply_symm_apply]
        obtain ⟨h1,h2⟩ := (graph_mem C D x).mp x.property
        exact Prod.ext (Prod.ext rfl h1.symm) (Prod.ext rfl h2.symm)
      right_inv := by intro p; simp
      map_add' := by intro x y; simp [map_add]
      map_smul' := by intro a x; simp [map_smul] }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end
end BMR
