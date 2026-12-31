import Posets
import Combs

namespace DY
open Finset Function
noncomputable section

def tailSets (s t:ℕ) : Finset (Finset (Label (s*t))) := by
  classical
  exact univ.filter (fun W=>∀w∈W,s≤w.val)

theorem alpha_outside_zero (s t:ℕ) (hs:0<s) (hK:Kreweras)
    (W:Finset (Label (s*t))) (h:¬∀w∈W,s≤w.val) :
    contribution (alphaEdges s t) W=0 := by
  classical
  haveI : IsEmpty (PosData (alphaEdges s t) W) := ⟨fun d=>by
    let p:=decodeData (alphaEdges s t) (alpha_natural s t hs) ⟨W,d⟩
    have hc:excedanceValues p.val=W:=posPerm_canonical W d.val d.prop.1 d.prop.2.1
    apply h
    intro w hw
    exact alpha_tail p w (by rw [hc]; exact hw)⟩
  rw [←contribution_count (alphaEdges s t) W hK]
  simp

theorem alpha_determinant (s t:ℕ) (hs:0<s) (hK:Kreweras) :
    (countGood (alphaEdges s t):ℤ)=∑W∈tailSets s t,contribution (alphaEdges s t) W := by
  classical
  rw [determinant_formula _ (alpha_natural s t hs) hK]
  symm
  apply sum_subset (filter_subset _ _)
  intro W _ hW
  apply alpha_outside_zero s t hs hK W
  simpa [tailSets] using hW

theorem beta_determinant (s t:ℕ) (ht:0<t) (hK:Kreweras) :
    (countGood (betaEdges s t):ℤ)=∑W:Finset (Label (s*t)),contribution (betaEdges s t) W :=
  determinant_formula _ (beta_natural s t ht) hK

end
end DY
