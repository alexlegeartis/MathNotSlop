module
public import Minimum
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.FinCases

@[expose] public section
open Finset
namespace HubEq
namespace ThreeWeb

abbrev Vert (m : Fin 3 → ℕ) := Fin 3 ⊕ (Σ i : Fin 3, Fin (m i))
variable (m : Fin 3 → ℕ)

def center (i : Fin 3) : Vert m := Sum.inl i
def leaf (i : Fin 3) (a : Fin (m i)) : Vert m := Sum.inr ⟨i,a⟩
def graph : SimpleGraph (Vert m) where
  Adj x y := match x,y with
    | .inl i, .inr a => i≠a.1
    | .inr a, .inl i => i≠a.1
    | _,_ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x => by cases x <;> simp⟩

@[simp] theorem center_leaf (i j : Fin 3) (a : Fin (m j)) :
    (graph m).Adj (center m i) (leaf m j a) ↔ i≠j := Iff.rfl
@[simp] theorem leaf_center (i j : Fin 3) (a : Fin (m j)) :
    (graph m).Adj (leaf m j a) (center m i) ↔ i≠j := Iff.rfl
@[simp] theorem center_center (i j : Fin 3) :
    ¬(graph m).Adj (center m i) (center m j) := id
@[simp] theorem leaf_leaf (i j : Fin 3) (a : Fin (m i)) (b : Fin (m j)) :
    ¬(graph m).Adj (leaf m i a) (leaf m j b) := id
@[simp] theorem center_inj {i j : Fin 3} : center m i=center m j ↔ i=j := by
  simp [center]
@[simp] theorem center_ne_leaf (i j : Fin 3) (a : Fin (m j)) :
    center m i ≠ leaf m j a := by simp [center,leaf]
@[simp] theorem leaf_ne_center (i j : Fin 3) (a : Fin (m j)) :
    leaf m j a ≠ center m i := (center_ne_leaf m i j a).symm

theorem leaf_type_eq {i j : Fin 3} {a : Fin (m i)} {b : Fin (m j)}
    (h : leaf m i a=leaf m j b) : i=j := by
  have hh : (Sigma.mk i a : Σ i : Fin 3, Fin (m i))=⟨j,b⟩ := Sum.inr.inj h
  exact congrArg Sigma.fst hh

theorem leaf_inj {i : Fin 3} {a b : Fin (m i)} (h : leaf m i a=leaf m i b) : a=b := by
  have hh : (Sigma.mk i a : Σ i : Fin 3, Fin (m i))=⟨i,b⟩ := Sum.inr.inj h
  simpa using hh

theorem other (i j : Fin 3) : ∃ k : Fin 3, k≠i ∧ k≠j := by
  fin_cases i <;> fin_cases j <;> decide

theorem two_other (i : Fin 3) : ∃ j k : Fin 3, j≠i ∧ k≠i ∧ j≠k := by
  obtain ⟨j,hj,_⟩ := other i i
  obtain ⟨k,hk,hkj⟩ := other i j
  exact ⟨j,k,hj,hk,hkj.symm⟩

theorem all_three {i j k t : Fin 3} (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    t=i ∨ t=j ∨ t=k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases t <;> simp_all

noncomputable def centers : Finset (Vert m) := univ.image (center m)
@[simp] theorem mem_centers {x : Vert m} : x∈centers m ↔ ∃ i, x=center m i := by
  simp [centers, eq_comm]

theorem centers_card : (centers m).card=3 := by
  classical
  rw [centers,card_image_of_injective]
  · simp
  · intro i j h
    exact (center_inj m).mp h

variable {m}
theorem graph_connected (hm : ∀ i, 2≤m i) : (graph m).Connected := by
  classical
  apply (SimpleGraph.connected_iff_exists_forall_reachable (G:=graph m)).mpr
  refine ⟨center m 0, ?_⟩
  intro z
  cases z with
  | inl i =>
    obtain ⟨k,hk0,hki⟩ := other 0 i
    let a : Fin (m k) := ⟨0,by have := hm k; omega⟩
    exact (SimpleGraph.Adj.reachable ((center_leaf m 0 k a).mpr hk0.symm)).trans
      (SimpleGraph.Adj.reachable ((leaf_center m i k a).mpr hki.symm))
  | inr s =>
    obtain ⟨i,hi,_⟩ := other s.1 s.1
    obtain ⟨k,hk0,hki⟩ := other 0 i
    let a : Fin (m k) := ⟨0,by have := hm k; omega⟩
    have hh := (SimpleGraph.Adj.reachable ((center_leaf m 0 k a).mpr hk0.symm)).trans
      (SimpleGraph.Adj.reachable ((leaf_center m i k a).mpr hki.symm))
    exact hh.trans (SimpleGraph.Adj.reachable ((center_leaf m i s.1 s.2).mpr hi))

theorem centers_hub : Hub (graph m) (centers m) := by
  intro x hx y hy
  cases x with
  | inl i => exact False.elim (hx ((mem_centers m).mpr ⟨i,rfl⟩))
  | inr a =>
    cases y with
    | inl j => exact False.elim (hy ((mem_centers m).mpr ⟨j,rfl⟩))
    | inr b =>
      obtain ⟨k,hka,hkb⟩ := other a.1 b.1
      have hk := (mem_centers m).mpr ⟨k,rfl⟩
      exact Or.inr (Or.inr ⟨center m k,hk,center m k,hk,hka,.refl hk,hkb⟩)

def pairLeaf (hm : ∀ i,2≤m i) (i : Fin 3) : Finset (Vert m) :=
  {leaf m i ⟨0,by have := hm i; omega⟩, leaf m i ⟨1,by have := hm i; omega⟩}

theorem pairLeaf_card (hm : ∀ i,2≤m i) (i : Fin 3) : (pairLeaf hm i).card=2 := by
  apply card_pair
  intro he
  have hh := leaf_inj m he
  have hval := congrArg Fin.val hh
  change (0:ℕ)=1 at hval
  omega

theorem pairLeaf_mem {hm : ∀ i,2≤m i} {i : Fin 3} {x : Vert m} (hx : x∈pairLeaf hm i) :
    ∃ a : Fin (m i), x=leaf m i a := by
  rcases mem_insert.mp hx with he|he
  · exact ⟨_,he⟩
  · exact ⟨_,mem_singleton.mp he⟩

theorem pairLeaf_disjoint (hm : ∀ i,2≤m i) {i j : Fin 3} (hne : i≠j) :
    Disjoint (pairLeaf hm i) (pairLeaf hm j) := by
  refine disjoint_left.mpr fun x hx hy=>?_
  obtain ⟨a,ha⟩ := pairLeaf_mem hx
  obtain ⟨b,hb⟩ := pairLeaf_mem hy
  exact hne (leaf_type_eq m (ha.symm.trans hb))

theorem other_exterior_leaf (hm : ∀ i,2≤m i) {U : Finset (Vert m)} (hU : U.card≤3)
    (i : Fin 3) : ∃ j, j≠i ∧ ∃ a : Fin (m j), leaf m j a∉U := by
  classical
  obtain ⟨j,k,hji,hki,hjk⟩ := two_other i
  by_contra! hnone
  have hj : pairLeaf hm j⊆U := by
    intro x hx
    obtain ⟨a,ha⟩ := pairLeaf_mem hx
    exact ha.symm ▸ hnone j hji a
  have hk : pairLeaf hm k⊆U := by
    intro x hx
    obtain ⟨a,ha⟩ := pairLeaf_mem hx
    exact ha.symm ▸ hnone k hki a
  have hh := card_le_card (union_subset hj hk)
  rw [card_union_of_disjoint (pairLeaf_disjoint hm hjk),pairLeaf_card,pairLeaf_card] at hh
  omega

theorem exterior_leaf_has_center (hm : ∀ i,2≤m i) {U : Finset (Vert m)}
    (hcard : U.card≤3) (hH : Hub (graph m) U) {i : Fin 3} {a : Fin (m i)}
    (ha : leaf m i a∉U) : ∃ j, j≠i ∧ center m j∈U := by
  obtain ⟨j,hji,b,hb⟩ := other_exterior_leaf hm hcard i
  rcases hH (leaf m i a) ha (leaf m j b) hb with h | h | ⟨x,hx,y,hy,ex,_,_⟩
  · exact False.elim (hji (leaf_type_eq m h).symm)
  · exact False.elim ((leaf_leaf m i j a b) h)
  · cases x with
    | inl k => exact ⟨k,ex,hx⟩
    | inr c => exact False.elim ex

theorem reach_isolated {U : Finset (Vert m)} {a b : Vert m}
    (hi : ∀ x∈U, ¬ (graph m).Adj a x)
    (h : Reach (graph m) U a b) : b=a := by
  induction h with
  | refl _ => rfl
  | tail _ hw e ih => exact False.elim (hi _ hw (ih ▸ e))

end ThreeWeb
end HubEq
