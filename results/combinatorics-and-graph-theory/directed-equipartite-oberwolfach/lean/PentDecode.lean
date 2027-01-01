import Models
import Pent62Cert
import Pent64Cert
import Pent14Cert
import PentFrameCert
namespace Oberwolfach

lemma encLocal_ord {h:ℕ} (x:(Fin 6⊕Fin h)×ZMod 5) :
    (encLocal h x).val<30 ↔ ordinary x.1 := by
  have H := encLocal_part x
  rcases x with ⟨x,c⟩
  rcases x with x|x
  · have hx:=x.isLt; simp [ordinary,finSumFinEquiv] at H ⊢
    change (encLocal h (Sum.inl x,c)).val /5=x.val at H
    exact by omega
  · simp [ordinary,finSumFinEquiv] at H ⊢
    change (encLocal h (Sum.inr x,c)).val /5=6+x.val at H
    omega

lemma sumFull {a b:ℕ} (i:Fin a⊕Fin b) :
    (finSumFinEquiv i).val<a ↔ (match i with | .inl _=>True | .inr _=>False) := by
  cases i with
  | inl x=>simp [finSumFinEquiv]
  | inr x=>simp [finSumFinEquiv]

lemma encLocal_edge {h:ℕ} (x y:(Fin 6⊕Fin h)×ZMod 5) :
    ((encLocal h x).val/5≠(encLocal h y).val/5 ∧
      ((encLocal h x).val<30 ∨ (encLocal h y).val<30)) ↔ missing x y := by
  rw [encLocal_part,encLocal_part,encLocal_ord,encLocal_ord,←localE_missing]
  change ((finSumFinEquiv x.1).val≠(finSumFinEquiv y.1).val ∧ (ordinary x.1∨ordinary y.1)) ↔ _
  simp [localE,←Fin.ext_iff]

lemma encLocal_support {h:ℕ} (i:Fin 30⊕Fin ((h-1)*5)) (x:(Fin 6⊕Fin h)×ZMod 5) :
    ((finSumFinEquiv i).val<30 ∨ (encLocal h x).val<30) ↔ inclSupport i x := by
  rw [sumFull,encLocal_ord,←localS_incl]
  cases i <;> simp [localS]

def pent62 : Incomplete 6 2 5 :=
  ⟨decodeDesign Pent62.design (encLocal 2) finSumFinEquiv encLocal_edge encLocal_support⟩
def pent64 : Incomplete 6 4 5 :=
  ⟨decodeDesign Pent64.design (encLocal 4) finSumFinEquiv encLocal_edge encLocal_support⟩

def pentFrame : Frame 7 3 5 := ⟨decodeDesign PentFrame.design encFrame finProdFinEquiv
  (by intro x y; unfold PentFrame.E; rw [encFrame_group,encFrame_group]; simp [frameEdge,Fin.ext_iff])
  (by intro i x; unfold PentFrame.S; rw [encFrame_group,group_index]; simp [frameSupport,Fin.ext_iff])⟩

lemma encPart14 (x:Fin 14×Fin 5) : (finProdFinEquiv x).val/5=x.1.val := by
  change (x.2.val+5*x.1.val)/5=_
  omega

def pent14 : Complete 14 5 5 := ⟨decodeDesign Pent14.design finProdFinEquiv (Equiv.refl _)
  (by intro x y; unfold Pent14.E; rw [encPart14,encPart14]; simp [equip,Fin.ext_iff])
  (by intro i x; rfl)⟩
end Oberwolfach
