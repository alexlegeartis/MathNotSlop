import Core
open Function
namespace Oberwolfach

def certDesign {N K t : ℕ} {E : Fin N → Fin N → Prop} {S : Fin K → Fin N → Prop}
    (next : Fin K → Fin N → Fin N) (lookup : Fin N → Fin N → Fin K)
    (closed : ∀ i x, S i x → S i (next i x))
    (valid : ∀ i x, S i x → E x (next i x))
    (period : ∀ i x, S i x → (next i)^[t] x = x)
    (least : ∀ i x, S i x → ∀ k : ℕ, 0 < k → k < t → (next i)^[k] x ≠ x)
    (inv : ∀ i x, S i x → lookup x (next i x) = i)
    (hit : ∀ x y, E x y → S (lookup x y) x ∧ next (lookup x y) x = y) :
    Design (Fin N) (Fin K) t E S where
  next := next
  closed := closed
  valid := valid
  period := period
  least := least
  cover := by
    intro x y h
    refine ⟨lookup x y, hit x y h, ?_⟩
    rintro i ⟨hi, rfl⟩
    exact (inv i x hi).symm

def decodeDesign {N K t : ℕ} {V I : Type}
    {E : Fin N → Fin N → Prop} {S : Fin K → Fin N → Prop}
    {R : V → V → Prop} {T : I → V → Prop}
    (D : Design (Fin N) (Fin K) t E S)
    (v : V ≃ Fin N) (j : I ≃ Fin K)
    (he : ∀ x y, E (v x) (v y) ↔ R x y)
    (hs : ∀ i x, S (j i) (v x) ↔ T i x) : Design V I t R T :=
  Oberwolfach.convert (relabel D v.symm j.symm) he hs

theorem leastFin {V : Type} {t : ℕ} {f : V → V} {x : V}
    (h : ∀ k : Fin t, 0 < k.val → f^[k.val] x ≠ x) :
    ∀ k : ℕ, 0 < k → k < t → f^[k] x ≠ x :=
  fun k hk ht => h ⟨k,ht⟩ hk
end Oberwolfach
