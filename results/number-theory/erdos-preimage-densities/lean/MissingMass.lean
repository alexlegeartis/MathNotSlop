import PeriodicTransfer
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators
namespace ErdosMultiplicity

theorem finite_fibre_mass (s t : Finset ℕ) (f : ℕ → ℕ) :
    (∑ y ∈ t, (fibre s f y).card) ≤ s.card := by
  let u := s.filter (fun x => f x∈t)
  have hu : ∀ x∈u,f x∈t := fun x hx => (Finset.mem_filter.mp hx).2
  have H := Finset.card_eq_sum_card_fiberwise hu
  have h (y : ℕ) (hy : y∈t) : u.filter (fun x => f x=y) = fibre s f y := by
    ext x
    simp only [u,fibre,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hs,_⟩,he⟩
      exact ⟨hs,he⟩
    · rintro ⟨hs,he⟩
      exact ⟨⟨hs,(by simpa [he] using hy)⟩,he⟩
  have e : (∑ y ∈ t, (fibre s f y).card) = u.card := by
    rw [H]
    exact Finset.sum_congr rfl fun y hy => congrArg Finset.card (h y hy).symm
  exact e.le.trans (Finset.card_filter_le _ _)

theorem missing_ge_collisions (s t : Finset ℕ) (f : ℕ → ℕ) (hsize : s.card≤t.card) :
    (t.filter (fun y => 2≤(fibre s f y).card)).card ≤
    (t.filter (fun y => (fibre s f y).card=0)).card := by
  let r := fun y => (fibre s f y).card
  let A := t.filter (fun y => 1≤r y)
  let B := t.filter (fun y => 2≤r y)
  let Z := t.filter (fun y => r y=0)
  have he : A.card+Z.card=t.card := by
    calc
      _ = (A∪Z).card := by
        symm
        apply Finset.card_union_of_disjoint
        apply Finset.disjoint_left.mpr
        intro x hA hZ
        have h₁ := (Finset.mem_filter.mp hA).2
        have h₀ := (Finset.mem_filter.mp hZ).2
        omega
      _ = t.card := by
        congr 1
        ext x
        simp only [A,Z,Finset.mem_union,Finset.mem_filter]
        constructor
        · intro H
          exact H.elim And.left And.left
        · intro H
          by_cases h : r x=0
          · exact Or.inr ⟨H,h⟩
          · exact Or.inl ⟨H,Nat.pos_of_ne_zero h⟩
  have hweight : A.card+B.card ≤ ∑ y∈t,r y := by
    have H (y : ℕ) : (if 1≤r y then (1:ℕ) else 0)+(if 2≤r y then (1:ℕ) else 0)≤r y := by
      split <;> split <;> omega
    simpa [A,B,Finset.sum_add_distrib,Finset.sum_boole] using
      (Finset.sum_le_sum (s:=t) (fun y _ => H y))
  have hm := (finite_fibre_mass s t f).trans hsize
  change (∑ y∈t,r y) ≤ t.card at hm
  change B.card≤Z.card
  omega

#print axioms missing_ge_collisions
end ErdosMultiplicity
