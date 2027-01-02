import Realize
import Mathlib.Data.Fintype.Perm
namespace Pouzet
open Finset Equiv
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
def pairs (m : ℕ) (x y : Fin m) := x.val / 2 = y.val / 2
def keeps {m : ℕ} (g : Perm (Fin m)) : Prop :=
  ∀ x y, (g x).val / 2 = (g y).val / 2 ↔ x.val / 2 = y.val / 2
instance {m : ℕ} (g : Perm (Fin m)) : Decidable (keeps g) := by unfold keeps; infer_instance
def groupSmall (m : ℕ) : Subgroup (Perm (Fin m)) where
  carrier := {g | keeps g}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun {g h} hg hh x y => (hg (h x) (h y)).trans (hh x y)
  inv_mem' := by
    intro g hg x y
    change (g.symm x).val / 2 = (g.symm y).val / 2 ↔ x.val / 2 = y.val / 2
    simpa only [Equiv.apply_symm_apply] using (hg (g.symm x) (g.symm y)).symm
def raw0 (s : Finset (Fin 1)) : Finset (B 0) := if s.card=0 then ∅ else {∅}
def raw1 (s : Finset (Fin 2)) : Finset (B 1) :=
  if s.card=0 then ∅ else if s.card=1 then {∅} else {∅,{0}}
def raw2 (s : Finset (Fin 4)) : Finset (B 2) :=
  if s.card=0 then ∅ else if s.card=1 then {∅} else
  if s.card=2 then (if s={0,1} ∨ s={2,3} then {∅,{0}} else {∅,{1}})
  else if s.card=3 then {∅,{0},{1}} else {∅,{0},{1},{0,1}}
def closedSmall {n : ℕ} (s : Finset (B n)) : Prop :=
  ∀ x : B n, x ∈ s → ∀ y : B n, y ⊆ x → y ∈ s
instance {n : ℕ} (s : Finset (B n)) : Decidable (closedSmall s) := by unfold closedSmall; infer_instance
local instance fp (m : ℕ) : Fintype (Perm (Fin m)) := fintypePerm
structure SmallCert {n m : ℕ} (f : Finset (Fin m) → Finset (B n)) : Prop where
  cl : ∀ s, closedSmall (f s)
  onto : ∀ t : Finset (B n), closedSmall t → ∃ s, f s = t
  card : ∀ s, (f s).card = s.card
  ord : ∀ s t, f s ⊆ f t ↔ ∃ g : Perm (Fin m), keeps g ∧ s.map g.toEmbedding ⊆ t
lemma small_order {n m : ℕ} {f : Finset (Fin m) → Finset (B n)} (h : SmallCert f)
    (s t : Finset (Fin m)) : f s ⊆ f t ↔ ∃ g : groupSmall m, s.map g.val.toEmbedding ⊆ t := by
  rw [h.ord]
  exact ⟨fun ⟨g,hg,e⟩ => ⟨⟨g,hg⟩,e⟩, fun ⟨g,e⟩ => ⟨g.val,g.property,e⟩⟩
lemma small_orbit {n m : ℕ} {f : Finset (Fin m) → Finset (B n)} (h : SmallCert f)
    (s t : Finset (Fin m)) : f s = f t ↔ ∃ g : groupSmall m, s.map g.val.toEmbedding = t := by
  constructor
  · intro e
    obtain ⟨g,hg⟩ := (small_order h s t).mp (by rw [e])
    exact ⟨g,eq_of_subset_of_card_le hg (by rw [card_map,← h.card s,← h.card t,e])⟩
  · rintro ⟨g,rfl⟩
    exact eq_of_subset_of_card_le ((small_order h _ _).mpr ⟨g,Subset.rfl⟩)
      (by rw [h.card,h.card,card_map])
def small_map {n m : ℕ} {f : Finset (Fin m) → Finset (B n)} (h : SmallCert f)
    (s : Finset (Fin m)) : FD n := ⟨f s,h.cl s⟩
lemma small_onto {n m : ℕ} {f : Finset (Fin m) → Finset (B n)} (h : SmallCert f) :
    Function.Surjective (small_map h) := by
  intro t
  obtain ⟨s,hs⟩ := h.onto t.val t.property
  exact ⟨s,Subtype.ext hs⟩
lemma cert0 : SmallCert raw0 := by constructor <;> decide +kernel
lemma cert1 : SmallCert raw1 := by constructor <;> decide +kernel

end Pouzet
