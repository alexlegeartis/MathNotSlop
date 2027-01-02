import Mathlib.Logic.Relation
namespace BL
variable {F E I : Type*}
def shares (inc : F → E → Prop) (x y : F) : Prop := ∃ e, inc x e ∧ inc y e
/-- The dual graph is connected, every ridge lies in at most two facets,
and each edge of a listed polygon has a distinct listed mate. -/
theorem exhaust (inc : F → E → Prop) (face : I → F) (seed : I)
    (connected : ∀ f, Relation.ReflTransGen (shares inc) (face seed) f)
    (two : ∀ x y z e, inc x e → inc y e → inc z e → x ≠ y → z = x ∨ z = y)
    (mate : ∀ i e, inc (face i) e → ∃ j, face i ≠ face j ∧ inc (face j) e) :
    Function.Surjective face := by
  intro f
  induction connected f with
  | refl => exact ⟨seed,rfl⟩
  | @tail x y _ h ih =>
    obtain ⟨i,rfl⟩ := ih
    obtain ⟨e,hx,hy⟩ := h
    obtain ⟨j,hij,hj⟩ := mate i e hx
    rcases two (face i) (face j) y e hx hj hy hij with h|h
    · exact ⟨i,h.symm⟩
    · exact ⟨j,h.symm⟩
theorem edge_exhaust (inc : F → E → Prop) (face : I → F)
    (all : Function.Surjective face) (edge : E → Prop)
    (covered : ∀ e, edge e ↔ ∃ f, inc f e) (e : E) :
    edge e ↔ ∃ i, inc (face i) e := by
  rw [covered]
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨i,rfl⟩ := all f
    exact ⟨i,hf⟩
  · rintro ⟨i,hi⟩
    exact ⟨face i,hi⟩
end BL
