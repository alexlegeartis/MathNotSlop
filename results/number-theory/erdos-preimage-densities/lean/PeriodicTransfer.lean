import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

namespace ErdosMultiplicity

def fibre (s : Finset ℕ) (f : ℕ → ℕ) (y : ℕ) : Finset ℕ :=
  s.filter (fun x => f x = y)

def changed (s : Finset ℕ) (f g : ℕ → ℕ) : Finset ℕ :=
  s.filter (fun x => f x ≠ g x)

theorem fibre_eq_of_avoids (s : Finset ℕ) (f g : ℕ → ℕ) (y : ℕ)
    (hy : y ∉ (changed s f g).image f ∪ (changed s f g).image g) :
    fibre s f y = fibre s g y := by
  ext x
  simp only [fibre, Finset.mem_filter]
  constructor
  · rintro ⟨hx, hxy⟩
    refine ⟨hx, ?_⟩
    by_contra h
    apply hy
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨x, Finset.mem_filter.mpr ⟨hx, fun he => h (he.symm.trans hxy)⟩, hxy⟩)
  · rintro ⟨hx, hxy⟩
    refine ⟨hx, ?_⟩
    by_contra h
    apply hy
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨x, Finset.mem_filter.mpr ⟨hx, fun he => h (he.trans hxy)⟩, hxy⟩)

theorem few_changed_fibres (s t : Finset ℕ) (f g : ℕ → ℕ) :
    (t.filter (fun y => (fibre s f y).card ≠ (fibre s g y).card)).card ≤
      2 * (changed s f g).card := by
  have hsub : t.filter (fun y => (fibre s f y).card ≠ (fibre s g y).card) ⊆
      (changed s f g).image f ∪ (changed s f g).image g := by
    intro y hy
    by_contra h
    exact (Finset.mem_filter.mp hy).2 (congrArg Finset.card (fibre_eq_of_avoids s f g y h))
  have hf : ((changed s f g).image f).card ≤ (changed s f g).card :=
    Finset.card_image_le
  have hg : ((changed s f g).image g).card ≤ (changed s f g).card :=
    Finset.card_image_le
  have hu := Finset.card_union_le ((changed s f g).image f) ((changed s f g).image g)
  have hc := Finset.card_le_card hsub
  omega

theorem level_count_transfer (s t : Finset ℕ) (f g : ℕ → ℕ) (k : ℕ) :
    let a := (t.filter (fun y => (fibre s f y).card = k)).card
    let b := (t.filter (fun y => (fibre s g y).card = k)).card
    a ≤ b + 2 * (changed s f g).card ∧ b ≤ a + 2 * (changed s f g).card := by
  let A := t.filter (fun y => (fibre s f y).card = k)
  let B := t.filter (fun y => (fibre s g y).card = k)
  let E := t.filter (fun y => (fibre s f y).card ≠ (fibre s g y).card)
  have ha : A ⊆ B ∪ E := by
    intro y hy
    obtain ⟨ht,hk⟩ := Finset.mem_filter.mp hy
    by_cases h : (fibre s g y).card = k
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, fun he => h (he.symm.trans hk)⟩)
  have hb : B ⊆ A ∪ E := by
    intro y hy
    obtain ⟨ht,hk⟩ := Finset.mem_filter.mp hy
    by_cases h : (fibre s f y).card = k
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, fun he => h (he.trans hk)⟩)
  have hA := (Finset.card_le_card ha).trans (Finset.card_union_le B E)
  have hB := (Finset.card_le_card hb).trans (Finset.card_union_le A E)
  have hE : E.card ≤ 2 * (changed s f g).card := few_changed_fibres s t f g
  change A.card ≤ B.card + 2 * (changed s f g).card ∧
    B.card ≤ A.card + 2 * (changed s f g).card
  omega

#print axioms level_count_transfer
end ErdosMultiplicity
