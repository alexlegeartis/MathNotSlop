import Size
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Push

namespace Mir
open Set

def GoodList (L : List (Set D)) : Prop := ∀ S∈L, Sparse S

theorem good_nil : GoodList [] := by simp [GoodList]
theorem good_singleton (S : Set D) (hs : Sparse S) : GoodList [S] := by
  intro T hT
  have h : T=S := by simpa using hT
  exact h.symm ▸ hs

theorem good_append {L M : List (Set D)} (hL : GoodList L) (hM : GoodList M) :
    GoodList (L++M) := by
  intro S hs
  rcases List.mem_append.mp hs with hs|hs
  · exact hL S hs
  · exact hM S hs

/-- At a given level, a sparse set kills at most one candidate. -/
theorem filler_index (t : ℕ→Bool) (n : ℕ) (L : List (Set D))
    (hL : GoodList L) (hn : L.length<n+1) :
    ∃ i : Fin (n+1), ∀ S∈L, mkD n t i∉S := by
  classical
  by_contra! h
  have H (i : Fin (n+1)) : ∃ j : Fin L.length, mkD n t i∈L.get j := by
    obtain ⟨S,hS,hi⟩ := h i
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hS
    exact ⟨j,hi⟩
  choose g hg using H
  have hg' : Function.Injective g := by
    intro i j e
    have H1 := hg i
    have H2 := hg j
    rw [←e] at H2
    exact mkD_index_inj n t (hL _ (List.get_mem L (g i)) _ H1 _ H2 rfl)
  have hc := Fintype.card_le_of_injective g hg'
  simp only [Fintype.card_fin] at hc
  omega

def Fill (t : ℕ→Bool) (N : ℕ) (L : List (Set D)) : Set D :=
  {d | (∃ n≥N, ∃ i : Fin (n+1), d=mkD n t i) ∧ ∀ S∈L,d∉S}

theorem filler_tail (t : ℕ→Bool) (N : ℕ) (L : List (Set D))
    (hL : GoodList L) : ∀ n≥max N L.length,
      ∃ d ∈ Fill t N L, level d=n := by
  intro n hn
  obtain ⟨i,hi⟩ := filler_index t n L hL (by omega)
  exact ⟨mkD n t i,⟨⟨n,(le_max_left _ _).trans hn,i,rfl⟩,hi⟩,rfl⟩

theorem filler_avoid {t : ℕ→Bool} {N : ℕ} {L : List (Set D)} {S : Set D}
    (hs : S∈L) : Disjoint (Fill t N L) S := by
  rw [Set.disjoint_left]
  intro d hd hS
  exact hd.2 S hs hS

theorem filler_merge (t : ℕ→Bool) (N M : ℕ) (L K : List (Set D)) :
    Fill t (max N M) (L++K) ⊆ Fill t N L ∩ Fill t M K := by
  intro d hd
  obtain ⟨⟨n,hn,i,he⟩,ha⟩ := hd
  exact ⟨⟨⟨n,(le_max_left _ _).trans hn,i,he⟩,
      fun S hs ↦ ha S (List.mem_append.mpr (Or.inl hs))⟩,
      ⟨⟨n,(le_max_right _ _).trans hn,i,he⟩,
      fun S hs ↦ ha S (List.mem_append.mpr (Or.inr hs))⟩⟩

theorem filler_level {t : ℕ→Bool} {N : ℕ} {L : List (Set D)} {d : D}
    (h : d∈Fill t N L) : N≤level d := by
  obtain ⟨n,hn,i,rfl⟩ := h.1
  exact hn

theorem filler_disjoint_tail {t u : ℕ→Bool} (h : t≠u) :
    ∃ N, ∀ L K : List (Set D), Disjoint (Fill t N L) (Fill u N K) := by
  obtain ⟨N,hN⟩ := branch_disjoint_tail h
  refine ⟨N,?_⟩
  intro L K
  rw [Set.disjoint_left]
  intro d hd he
  obtain ⟨n,hn,i,hdi⟩ := hd.1
  obtain ⟨m,hm,j,hdj⟩ := he.1
  have hnm : n=m := by
    simpa only [level_mkD] using congrArg level (hdi.symm.trans hdj)
  subst m
  exact hN n hn i j (hdi.symm.trans hdj)
end Mir
