import Models
import Base4
import Base7
namespace Oberwolfach

def BaseFrame (u:ℕ) := Design (Fin u×Fin 3) (Fin u×Fin 3) 3
  (fun x y=>x.1≠y.1) (fun i x=>x.1≠i.1)

lemma encGroup {u:ℕ} (x:Fin u×Fin 3) : (finProdFinEquiv x).val/3=x.1.val := by
  change (x.2.val+3*x.1.val)/3=_
  omega

def base4 : BaseFrame 4 :=
  decodeDesign Base4.design finProdFinEquiv finProdFinEquiv
    (by intro x y; unfold Base4.E; rw [encGroup,encGroup]; simp [Fin.ext_iff])
    (by intro i x; unfold Base4.S; rw [encGroup,encGroup]; simp [Fin.ext_iff])

def base7 : BaseFrame 7 :=
  decodeDesign Base7.design finProdFinEquiv finProdFinEquiv
    (by intro x y; unfold Base7.E; rw [encGroup,encGroup]; simp [Fin.ext_iff])
    (by intro i x; unfold Base7.S; rw [encGroup,encGroup]; simp [Fin.ext_iff])

def groupIndex (u t:ℕ) [NeZero t] :
    ((Fin u×Fin 3)×ZMod t) ≃ Fin u×Fin (3*t) :=
  (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (mulIndex 3 t))

def frameLift {u t:ℕ} [Fact t.Prime] (D:BaseFrame u) (ht:3≤t) (ho:t%2=1)
    (hu:u≤t) : Design ((Fin u×Fin 3)×ZMod t) (Fin u×Fin (3*t)) t frameEdge frameSupport := by
  let k := (t-3)/2
  have he : 3+2*k=t := by dsimp [k]; omega
  let P : Phases (Fin u×Fin 3) (Fin u×Fin 3) t (fun x y=>x.1≠y.1) (fun i x=>x.1≠i.1) :=
    he ▸ extendWord (triangleWord D) (by decide) (fun _ _ h=>h.symm) k
  let A (x:Fin u×Fin 3):ZMod t := slopeA t x.1.val
  let B (x:Fin u×Fin 3):ZMod t := slopeB t x.1.val
  have hlt : ∀x:Fin u×Fin 3,x.1.val<t := fun x=>x.1.isLt.trans_le hu
  let L := affine P A B (fun x=>slope_ne (hlt x)) (fun x y h=>slope_det (hlt x) (hlt y) (fun hv=>h (Fin.ext hv)))
  let q := groupIndex u t
  apply convert (relabel L (Equiv.refl _) q)
  · intro x y; rfl
  · intro i x
    obtain ⟨i',rfl⟩:=q.surjective i
    rw [q.symm_apply_apply]
    rfl
end Oberwolfach
