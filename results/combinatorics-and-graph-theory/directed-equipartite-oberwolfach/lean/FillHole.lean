import Paste
namespace Oberwolfach
noncomputable section
variable {A W F J K : Type} {t : ℕ}

def fillHole (D : Design ((A ⊕ W) × F) (J ⊕ K) t missing inclSupport)
    (H : Design (W × F) K t equip full) :
    Design ((A ⊕ W) × F) (J ⊕ K) t equip full := by
  let v : W × F → (A ⊕ W) × F := fun x => (.inr x.1,x.2)
  let i : K → J ⊕ K := Sum.inr
  have hv : Function.Injective v := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h; simpa [v] using h
  have hi : Function.Injective i := by intro x y h; simpa [i] using h
  let R : Bool → ((A ⊕ W) × F) → ((A ⊕ W) × F) → Prop
    | false => missing
    | true => fun x y => ∃ a b, v a=x ∧ v b=y ∧ equip a b
  let S : Bool → (J ⊕ K) → ((A ⊕ W) × F) → Prop
    | false => inclSupport
    | true => fun j x => ∃ k a, i k=j ∧ v a=x ∧ full k a
  have d : ∀ q, Design ((A ⊕ W) × F) (J ⊕ K) t (R q) (S q) := by
    intro q; cases q
    · exact D
    · exact expand H v i hv hi
  have boolEx (P : Bool → Prop) : (∃ q, P q) ↔ P false ∨ P true := by
    constructor
    · rintro ⟨q,h⟩; cases q; exact Or.inl h; exact Or.inr h
    · rintro (h|h); exact ⟨false,h⟩; exact ⟨true,h⟩
  refine paste (A := R) (B := S) d ?_ ?_ ?_ ?_
  · rintro ⟨a|a,b⟩ ⟨c|c,d'⟩ <;> simp [boolEx,R,missing,equip,v,Prod.exists]
  · rintro ⟨a|a,b⟩ ⟨c|c,d'⟩ q r <;> cases q <;> cases r <;>
      simp [R,missing,equip,v,Prod.exists]
  · rintro (j|j) ⟨a|a,b⟩ <;> simp [boolEx,S,full,inclSupport,i,v,Prod.exists]
  · rintro (j|j) ⟨a|a,b⟩ q r <;> cases q <;> cases r <;>
      simp [S,full,inclSupport,i,v,Prod.exists]
end
end Oberwolfach
