import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
namespace Spare
variable {V : Type} [DecidableEq V] {n : ℕ}
omit [DecidableEq V] in
theorem untouched (D : Finset V) (f : V → Fin n) (h : D.card < n) :
    ∃ i : Fin n, ∀ v, f v = i → v ∉ D := by
  classical
  by_contra! hbad
  have H : Finset.univ ⊆ D.image f := by
    intro i _
    obtain ⟨v,e,hv⟩ := hbad i
    exact Finset.mem_image.mpr ⟨v,hv,e⟩
  have B := (Finset.card_le_card H).trans Finset.card_image_le
  exact (not_le_of_gt h) (by simpa using B)

theorem survives (D : Finset V) (g : Fin n → V) (hg : Function.Injective g)
    (h : D.card < n) : ∃ i, g i ∉ D := by
  by_contra! bad
  have H : Finset.univ.image g ⊆ D := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact bad i
  have B := Finset.card_le_card H
  rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin] at B
  exact (not_le_of_gt h) B
end Spare
