import Core
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
namespace Oberwolfach

/-- The factor containing the outgoing arc from x identifies a full factor
with its unique outgoing neighbour. -/
noncomputable def factorNeighborEquiv {V I:Type*} {t:ℕ} {E:V→V→Prop}
    (D:Design V I t E full) (x:V) : I≃{y:V // E x y} := by
  refine Equiv.ofBijective (fun i=>⟨D.next i x,D.valid i x trivial⟩) ⟨?_,?_⟩
  · intro i j h
    have he := D.valid i x trivial
    obtain ⟨z,_,hz⟩ := D.cover x (D.next i x) he
    exact (hz i ⟨trivial,rfl⟩).trans (hz j ⟨trivial,(congrArg Subtype.val h).symm⟩).symm
  · intro y
    obtain ⟨i,hi,_⟩ := D.cover x y.val y.property
    exact ⟨i,Subtype.ext hi.2⟩

lemma factor_count {n m t:ℕ} {I:Type*} [Fintype I] (hn:0<n) (hm:0<m)
   (D:Design (Fin n×Fin m) I t equip full) : Fintype.card I=(n-1)*m := by
  classical
  let x : Fin n×Fin m := (⟨0,hn⟩,⟨0,hm⟩)
  letI : Fintype {y:Fin n×Fin m // equip x y} := Fintype.ofFinite _
  let e : {y:Fin n×Fin m // equip x y} ≃ {j:Fin n // j≠x.1}×Fin m :=
    { toFun := fun y=>(⟨y.val.1,y.property.symm⟩,y.val.2)
      invFun := fun y=>⟨(y.1.val,y.2),y.1.property.symm⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  calc
    Fintype.card I = Fintype.card {y:Fin n×Fin m // equip x y} := Fintype.card_congr (factorNeighborEquiv D x)
    _ = Fintype.card ({j:Fin n // j≠x.1}×Fin m) := Fintype.card_congr e
    _ = (n-1)*m := by
      rw [Fintype.card_prod,Fintype.card_subtype_compl (fun j:Fin n=>j=x.1),Fintype.card_subtype_eq,Fintype.card_fin,Fintype.card_fin]

/-- Arbitrarily indexed finite full factorization implies the exact Complete
model with (n−1)m factors. This justifies the source interfaces. -/
theorem complete_of_design {n m t:ℕ} {I:Type*} [Fintype I]
   (hn:0<n) (hm:0<m) (D:Design (Fin n×Fin m) I t equip full) : Complete n m t := by
  let q : I≃Fin ((n-1)*m) := Fintype.equivOfCardEq (by rw [Fintype.card_fin];exact factor_count hn hm D)
  refine ⟨convert (relabel D (Equiv.refl _) q) ?_ ?_⟩
  · intro x y; rfl
  · intro i x; rfl
end Oberwolfach
