import Fibres
open Finset
namespace Trace
variable {n d s a b : ℕ}
def boundaryEquiv (h : s=a+b) : Layer s b ≃ Layer s a where
  toFun v := ⟨v.valᶜ,by have H:=compl_card v; omega⟩
  invFun u := ⟨u.valᶜ,by have H:=compl_card u; omega⟩
  left_inv v := Subtype.ext (compl_compl v.val)
  right_inv u := Subtype.ext (compl_compl u.val)
theorem boundary_bad (h : s=a+b) (B : Finset (Layer s b)) :
    bad a B = B.map (boundaryEquiv h).toEmbedding := by
  ext u
  simp only [mem_bad,mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨v,hv,hd⟩
    exact ⟨v,hv,Subtype.ext (disjoint_eq_compl hd (by rw [u.property,v.property,h])).symm⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v,hv,disjoint_compl_left⟩
theorem boundary_valid (h : s=a+b) (hab : a<b) (F : Family n d s a b)
    (hf : ∀ U, Cross (F.1 U) (F.2 U)) : Valid F := by
  refine ⟨hf,fun U V _ u _ v _ hdis => ?_⟩
  have H := disjoint_card hdis
  rw [u.property,v.property] at H; omega
theorem boundary_size (h : s=a+b) (F : Family n d s a b) (hf : Valid F) :
    size F ≤ Fintype.card (Layer n d)*Fintype.card (Layer s b) := by
  have H (U : Layer n d) : (F.1 U).card ≤ ((bad a (F.2 U))ᶜ).card := card_le_card (cross_bad.mp (hf.1 U))
  have C (U : Layer n d) : (F.1 U).card+(F.2 U).card ≤ Fintype.card (Layer s b) := by
    have E := H U
    rw [card_compl,boundary_bad h,card_map,Fintype.card_congr (boundaryEquiv h).symm] at E
    have hu := card_le_univ (F.2 U)
    omega
  unfold size
  calc
    _ ≤ ∑ _U : Layer n d, Fintype.card (Layer s b) := sum_le_sum fun U _ => C U
    _ = _ := by simp
theorem boundary_complete_size (h : s=a+b) (B : Layer n d → Finset (Layer s b)) :
    size (complete B : Family n d s a b) = Fintype.card (Layer n d)*Fintype.card (Layer s b) := by
  unfold size complete
  simp only [card_compl,boundary_bad h,card_map,Fintype.card_congr (boundaryEquiv h).symm]
  simp_rw [Nat.sub_add_cancel (card_le_univ (B _))]
  simp
theorem boundary_class (h : s=a+b) (hab : a<b) (F : Family n d s a b) :
    Maximal F ↔ ∀ U, F.1 U = (bad a (F.2 U))ᶜ := by
  constructor
  · intro hm U
    have E := congrArg (fun T : Family n d s a b => T.1 U) (max_complete hm)
    exact E
  · intro hf
    have E : F=complete F.2 := Prod.ext (funext hf) rfl
    have V : Valid F :=
      boundary_valid h hab F fun U => cross_bad.mpr (by rw [hf U])
    refine ⟨V,fun T ht => ?_⟩
    rw [E,boundary_complete_size h]
    exact boundary_size h T ht
end Trace
