import Core
import Mathlib.Logic.Equiv.Fin.Basic
namespace Oberwolfach
def encLocal (h : ℕ) : ((Fin 6 ⊕ Fin h) × ZMod 5) ≃ Fin ((6+h)*5) :=
  (Equiv.prodCongr finSumFinEquiv (ZMod.finEquiv 5).toEquiv.symm).trans finProdFinEquiv
def encFrame : ((Fin 7 × Fin 3) × ZMod 5) ≃ Fin 105 :=
  (Equiv.prodCongr finProdFinEquiv (ZMod.finEquiv 5).toEquiv.symm).trans finProdFinEquiv

lemma encLocal_part {h : ℕ} (x : (Fin 6 ⊕ Fin h) × ZMod 5) :
    (encLocal h x).val / 5 = (finSumFinEquiv x.1).val := by
  let j := (ZMod.finEquiv 5).symm x.2
  change (j.val + 5 * (finSumFinEquiv x.1).val) / 5 = _
  omega

lemma encFrame_group (x : (Fin 7 × Fin 3) × ZMod 5) :
    (encFrame x).val / 15 = x.1.1.val := by
  let j := (ZMod.finEquiv 5).symm x.2
  change (j.val + 5 * (x.1.2.val + 3*x.1.1.val)) / 15 = _
  omega

lemma group_index (x : Fin 7 × Fin 15) :
    (finProdFinEquiv x).val / 15 = x.1.val := by
  change (x.2.val + 15*x.1.val) / 15 = _
  omega
end Oberwolfach
