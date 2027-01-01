module
public import Trace
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section
open Finset
namespace HubEq
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem internal_pair {C : Finset V} (L : LineOrder G C) {x : V} (hx : x∈C)
    (h1 : 0<L.rank x) (h2 : L.rank x+1<C.card) :
    ∃ a∈C, ∃ b∈C, a≠b ∧
      ∀ y∈C, G.Adj x y ↔ y=a ∨ y=b := by
  obtain ⟨a,ha,haR⟩ := L.onto (L.rank x-1) (by omega)
  obtain ⟨b,hb,hbR⟩ := L.onto (L.rank x+1) h2
  refine ⟨a,ha,b,hb,?_,?_⟩
  · intro he
    rw [he,hbR] at haR
    omega
  · intro y hy
    rw [L.adj x hx y hy]
    constructor
    · rintro (he|he)
      · exact Or.inr (L.inj y hy b hb (by omega))
      · exact Or.inl (L.inj y hy a ha (by omega))
    · rintro (rfl|rfl)
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)

/-- Literal internal degree 2 in the ambient simple graph. -/
def DegreeThread (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) : Prop :=
  ∃ L : LineOrder G C, ∀ x∈C, 0<L.rank x → L.rank x+1<C.card → G.degree x=2

theorem thread_iff_degree {C : Finset V} : Thread G C ↔ DegreeThread G C := by
  constructor
  · rintro ⟨L,hi⟩
    refine ⟨L,?_⟩
    intro x hx h1 h2
    obtain ⟨a,ha,b,hb,hab,he⟩ := internal_pair L hx h1 h2
    have hh : G.neighborFinset x={a,b} := by
      ext y
      rw [G.mem_neighborFinset]
      constructor
      · intro hy
        rcases (he y (hi x hx h1 h2 y hy)).mp hy with rfl|rfl
        · simp
        · simp
      · intro hy
        rcases mem_insert.mp hy with hy|hy
        · subst y
          exact (he a ha).mpr (Or.inl rfl)
        · have e := mem_singleton.mp hy
          subst y
          exact (he b hb).mpr (Or.inr rfl)
    rw [←G.card_neighborFinset_eq_degree,hh,card_pair hab]
  · rintro ⟨L,hd⟩
    refine ⟨L,?_⟩
    intro x hx h1 h2 y hxy
    obtain ⟨a,ha,b,hb,hab,he⟩ := internal_pair L hx h1 h2
    have hs : ({a,b}:Finset V)⊆G.neighborFinset x := by
      intro z hz
      rw [G.mem_neighborFinset]
      rcases mem_insert.mp hz with hz|hz
      · subst z
        exact (he a ha).mpr (Or.inl rfl)
      · have e := mem_singleton.mp hz
        subst z
        exact (he b hb).mpr (Or.inr rfl)
    have hcard : (G.neighborFinset x).card≤({a,b}:Finset V).card := by
      rw [G.card_neighborFinset_eq_degree,hd x hx h1 h2,card_pair hab]
    have hEq : ({a,b}:Finset V)=G.neighborFinset x := eq_of_subset_of_card_le hs hcard
    have hy : y∈({a,b}:Finset V) := by
      rw [hEq,G.mem_neighborFinset]
      exact hxy
    rcases mem_insert.mp hy with rfl|hy
    · exact ha
    · exact mem_singleton.mp hy ▸ hb

#print axioms HubEq.thread_iff_degree
end HubEq
