module
public import Degree
public import Semantics
public import Sharp

@[expose] public section
open Finset
namespace HubEq
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V}

theorem minCard_congr {P Q : Finset V → Prop} (hp : ∃ U,P U) (hq : ∃ U,Q U)
    (he : ∀ U,P U ↔ Q U) : minCard P hp=minCard Q hq := by
  obtain ⟨U,hU,hu⟩ := minCard_spec hp
  obtain ⟨W,hW,hw⟩ := minCard_spec hq
  apply le_antisymm
  · rw [←hw]
    exact minCard_le hp ((he W).mpr hW)
  · rw [←hu]
    exact minCard_le hq ((he U).mp hU)

def PathCHub (G : SimpleGraph V) (U : Finset V) : Prop :=
  PathHub G U ∧ (U=∅ ∨ (G.induce (↑U : Set V)).Connected)

theorem chub_iff_pathCHub {U : Finset V} : CHub G U ↔ PathCHub G U := by
  simp only [CHub,PathCHub,hub_iff_pathHub,conn_induced]

noncomputable def literalH (G : SimpleGraph V) : ℕ :=
  minCard (PathHub G) ⟨univ,hub_iff_pathHub.mp (hub_univ G)⟩

noncomputable def literalHC (G : SimpleGraph V) (hG : G.Connected) : ℕ :=
  minCard (PathCHub G) ⟨univ,chub_iff_pathCHub.mp (cd_chub (cd_univ hG))⟩

theorem literal_h_eq : literalH G=hNumber G := by
  unfold literalH hNumber
  exact minCard_congr _ _ fun U => hub_iff_pathHub.symm

theorem literal_hc_eq (hG : G.Connected) : literalHC G hG=hcNumber G hG := by
  unfold literalHC hcNumber
  exact minCard_congr _ _ fun U => chub_iff_pathCHub.symm

section Degree
variable [DecidableRel G.Adj]

def LiteralComponents (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : Prop :=
  2≤(components G U).card ∧ (components G U).card≤3 ∧
  ∀ C∈components G U, DegreeThread G C

def LiteralFirst (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : Prop :=
  ∃ D : Finset V, (G.induce (↑D : Set V)).Connected ∧ Dominates G D ∧
  (D\U).card≤(U\D).card ∧ ∀ C∈components G U, ∃ L : LineOrder G C,
    (∀ x∈C, 0<L.rank x → L.rank x+1<C.card → G.degree x=2) ∧ ShortInterval L D

def LiteralSecond (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : Prop :=
  ∃ W : Finset V, PathHub G W ∧ DegreeThread G W ∧ W.card=U.card

theorem literal_components_iff {U : Finset V} : LiteralComponents G U ↔ ThreadComponents G U := by
  simp only [LiteralComponents,ThreadComponents,←thread_iff_degree]

theorem literal_second_iff {U : Finset V} : LiteralSecond G U ↔ SecondTest G U := by
  simp only [LiteralSecond,SecondTest,←hub_iff_pathHub,←thread_iff_degree]

/-- First test checks exactly the existence of a connected dominating set of
the original size, and each deletion is an interval of at most two vertices. -/
theorem literal_first_iff {U : Finset V} (hT : LiteralComponents G U) :
    LiteralFirst G U ↔ FirstTest G U := by
  have ht := literal_components_iff.mp hT
  constructor
  · rintro ⟨D,hconn,hdom,hbudget,_⟩
    exact (first_iff_cd ht).mpr ⟨D,⟨conn_induced.mpr hconn,hdom⟩,(budget_equiv U D).mp hbudget⟩
  · rintro ⟨D,hD,hbudget,hinterval⟩
    refine ⟨D,conn_induced.mp hD.1,hD.2,hbudget,?_⟩
    intro C hc
    obtain ⟨L,hinside,hs⟩ := hinterval C hc
    refine ⟨L,?_,hs⟩
    intro x hx h1 h2
    obtain ⟨a,ha,b,hb,hab,he⟩ := internal_pair L hx h1 h2
    have hh : G.neighborFinset x={a,b} := by
      ext y
      simp only [G.mem_neighborFinset,mem_insert,mem_singleton]
      constructor
      · intro hy
        exact (he y (hinside x hx h1 h2 y hy)).mp hy
      · rintro (rfl|rfl)
        · exact (he y ha).mpr (Or.inl rfl)
        · exact (he y hb).mpr (Or.inr rfl)
    rw [←G.card_neighborFinset_eq_degree,hh,card_pair hab]

/-- Hamburger–Vandell–Walsh (West REGS 2007), Problem 1.
For the literal source path definition and ordinary induced connectivity,
this is the exact equality criterion in terms of two or three threads
having degree-two internal vertices and the two finite tests. -/
theorem original_equality (hG : G.Connected) :
    literalH G=literalHC G hG ↔
      ¬∃ U : Finset V, PathHub G U ∧ LiteralComponents G U ∧
        ¬LiteralFirst G U ∧ ¬LiteralSecond G U := by
  rw [literal_h_eq,literal_hc_eq,characterize_equality hG]
  apply not_congr
  constructor
  · rintro ⟨U,hU,hT,h1,h2⟩
    have ht := literal_components_iff.mpr hT
    exact ⟨U,hub_iff_pathHub.mp hU,ht,
      fun h=>h1 ((literal_first_iff ht).mp h),
      fun h=>h2 (literal_second_iff.mp h)⟩
  · rintro ⟨U,hU,hT,h1,h2⟩
    exact ⟨U,hub_iff_pathHub.mpr hU,literal_components_iff.mp hT,
      fun h=>h1 ((literal_first_iff hT).mpr h),
      fun h=>h2 (literal_second_iff.mpr h)⟩

theorem original_every_minimum (hG : G.Connected) (hgap : literalH G<literalHC G hG)
    {U : Finset V} (hU : PathHub G U) (hsize : U.card=literalH G) :
    LiteralComponents G U ∧ ¬LiteralFirst G U ∧ ¬LiteralSecond G U := by
  rw [literal_h_eq,literal_hc_eq] at hgap
  rw [literal_h_eq] at hsize
  obtain ⟨ht,h1,h2⟩ := gap_minimum_threads hG hgap (hub_iff_pathHub.mpr hU) hsize
  have hd := literal_components_iff.mpr ht
  exact ⟨hd,fun h=>h1 ((literal_first_iff hd).mp h),fun h=>h2 (literal_second_iff.mp h)⟩
end Degree

#print axioms HubEq.original_equality
#print axioms HubEq.original_every_minimum
#print axioms HubEq.basic_chain
#print axioms HubEq.complete_zero
#print axioms HubEq.hub_iff_pathHub
#print axioms HubEq.conn_induced
#print axioms HubEq.thread_iff_degree
#print axioms HubEq.characterize_strict_gap
#print axioms HubEq.characterize_equality
#print axioms HubEq.first_iff_cd
#print axioms HubEq.ThreeWeb.sharp_family
#print axioms HubEq.thread_candidates_card
#print axioms HubEq.hub_candidates_card
#print axioms HubEq.smallSets_card
#print axioms HubEq.first_small_edits
#print axioms HubEq.bounded_recognition
#print axioms HubEq.thread_checked_iff
#print axioms HubEq.recognition_trace
end HubEq
