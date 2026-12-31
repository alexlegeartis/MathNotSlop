import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Prod
namespace Fibres
variable {m r : ℕ}
abbrev Pos (w : Fin m → Bool) (b : Bool) := {i // w i = b}
abbrev Match (w : Fin m → Bool) (r : ℕ) :=
  {f : Fin m ↪ Bool × Fin r // ∀ i, (f i).1 = w i}
def splitF (w : Fin m → Bool) (f : Match w r) (b : Bool) : Pos w b ↪ Fin r :=
  ⟨fun i => (f.val i.val).2, by
    intro i j h
    apply Subtype.ext
    apply f.val.injective
    exact Prod.ext ((f.property i.val).trans (i.property.trans
      (j.property.symm.trans (f.property j.val).symm))) h⟩
def joinF (w : Fin m → Bool) (g : ∀ b, Pos w b ↪ Fin r) : Match w r :=
  ⟨⟨fun i => (w i, g (w i) ⟨i,rfl⟩), by
    intro i j h
    have e : w i = w j := congrArg Prod.fst h
    have t : g (w i) ⟨i,rfl⟩ = g (w i) ⟨j,e.symm⟩ := by
      have hh : g (w i) ⟨i,rfl⟩ = g (w j) ⟨j,rfl⟩ := congrArg Prod.snd h
      exact hh.trans (by generalize w i = b at e ⊢; subst b; rfl)
    exact congrArg Subtype.val ((g (w i)).injective t)⟩, fun _ => rfl⟩
def equiv (w : Fin m → Bool) (r : ℕ) : Match w r ≃ (∀ b, Pos w b ↪ Fin r) where
  toFun := splitF w
  invFun := joinF w
  left_inv f := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    apply Prod.ext
    · exact (f.property i).symm
    · rfl
  right_inv g := by
    funext b
    apply Function.Embedding.ext
    rintro ⟨i,hi⟩
    subst b
    rfl
open scoped Classical
noncomputable def pair (w : Fin m → Bool) (r : ℕ) :
    Match w r ≃ ((Pos w false ↪ Fin r) × (Pos w true ↪ Fin r)) :=
  (equiv w r).trans {
    toFun := fun g => (g false, g true)
    invFun := fun p b => match b with | false => p.1 | true => p.2
    left_inv := by intro g; funext b; cases b <;> rfl
    right_inv := by intro p; rfl }
theorem count (w : Fin m → Bool) (r : ℕ) [Fintype (Match w r)] :
    Fintype.card (Match w r) =
    r.descFactorial (Fintype.card (Pos w false)) *
    r.descFactorial (Fintype.card (Pos w true)) := by
  rw [Fintype.card_congr (pair w r), Fintype.card_prod]
  simp only [Fintype.card_embedding_eq, Fintype.card_fin]
end Fibres
