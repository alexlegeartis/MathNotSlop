import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
namespace Katona
open Finset
theorem count_directed {X : Type*} (R : X → X → Prop) [DecidableRel R]
    (Y : Finset X) (parent : X → X)
    (h : ∀ x ∈ Y, ∀ y ∈ Y, R x y → parent x = y ∨ parent y = x) :
    ((Y ×ˢ Y).filter (fun z => R z.1 z.2)).card ≤ 2*Y.card := by
  classical
  let A := Y.image (fun x => (x,parent x))
  let B := Y.image (fun y => (parent y,y))
  have hs : (Y ×ˢ Y).filter (fun z => R z.1 z.2) ⊆ A ∪ B := by
    rintro ⟨x,y⟩ hz
    obtain ⟨hxy,hr⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    rcases h x hx y hy hr with he|he
    · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨x,hx,Prod.ext rfl he⟩))
    · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨y,hy,Prod.ext he rfl⟩))
  rw [Nat.two_mul]
  exact (card_le_card hs).trans ((card_union_le A B).trans (Nat.add_le_add card_image_le card_image_le))
end Katona
