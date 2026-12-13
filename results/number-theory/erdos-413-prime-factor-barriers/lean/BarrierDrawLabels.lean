import BarrierVectorCount
import Mathlib.Data.Fintype.Sigma
open scoped BigOperators
namespace OSP.Erdos413

open scoped Classical in
noncomputable def drawLabel {J P : Type*} {k : J → ℕ}
    (a : (Σ j, Fin (k j)) ↪ P) (p : P) : Option J :=
  if h : ∃ s, a s = p then some (Classical.choose h).1 else none

theorem drawLabel_eq {J P : Type*} {k : J → ℕ}
    (a : (Σ j, Fin (k j)) ↪ P) (p : P) (j : J) :
    drawLabel a p = some j ↔ ∃ i : Fin (k j), a ⟨j,i⟩ = p := by
  classical
  unfold drawLabel
  split
  next h =>
    let s := Classical.choose h
    have hs : a s = p := Classical.choose_spec h
    change some s.1 = some j ↔ _
    constructor
    · intro he
      have hh := Option.some.inj he
      subst j
      exact ⟨s.2,hs⟩
    · rintro ⟨i,hi⟩
      have h' : s = ⟨j,i⟩ := a.injective (hs.trans hi.symm)
      simp [h']
  next h =>
    constructor
    · simp
    · rintro ⟨i,hi⟩
      exact False.elim (h ⟨⟨j,i⟩,hi⟩)

noncomputable def drawColorEquiv {J P : Type*} {k : J → ℕ}
    (a : (Σ j, Fin (k j)) ↪ P) (j : J) :
    Fin (k j) ≃ {p : P // drawLabel a p = some j} := by
  refine Equiv.ofBijective (fun i => ⟨a ⟨j,i⟩,(drawLabel_eq a _ j).mpr ⟨i,rfl⟩⟩) ?_
  constructor
  · intro i i' h
    have e : (⟨j,i⟩ : Σ j, Fin (k j)) = ⟨j,i'⟩ := a.injective (congrArg Subtype.val h)
    simpa using e
  · rintro ⟨p,hp⟩
    obtain ⟨i,hi⟩ := (drawLabel_eq a p j).mp hp
    exact ⟨i,Subtype.ext hi⟩

open scoped Classical in
theorem drawLabel_exactCounts {J P : Type*} [Fintype P] [DecidableEq J] {k : J → ℕ}
    (a : (Σ j, Fin (k j)) ↪ P) : exactCounts (drawLabel a) k := by
  classical
  intro j
  have E := Fintype.card_congr (drawColorEquiv a j)
  simpa [Fintype.card_subtype] using E.symm

#print axioms drawLabel_exactCounts
end OSP.Erdos413
