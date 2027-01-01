import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

open Finset
namespace Graffiti247

/-- `b` dense blocks of size `n` and `s` cut vertices. -/
abbrev V (b n s : ℕ) := Fin s ⊕ (Fin b × Fin n)

/-- The nonfixed points of the involution are exactly the designated vertices.
Each such vertex loses its mate edge and has one edge to its port. -/
structure Model (n s:ℕ) where
  mate : Fin n → Fin n
  port : Fin n → Option (Fin s)
  inv : Function.Involutive mate
  designated : ∀ x, port x ≠ none ↔ mate x ≠ x

variable {b n s:ℕ} (M:Model n s)

namespace Model
def Adj : V b n s → V b n s → Prop
  | .inl _, .inl _ => False
  | .inl j, .inr (_,x) => M.port x = some j
  | .inr (_,x), .inl j => M.port x = some j
  | .inr (i,x), .inr (j,y) => i = j ∧ x ≠ y ∧ M.mate x ≠ y

lemma mate_ne_symm {x y:Fin n} (h:M.mate x ≠ y) : M.mate y ≠ x := by
  intro h'; apply h; rw [←h',M.inv]

def graph (b:ℕ) : SimpleGraph (V b n s) where
  Adj := Adj M
  symm := by
    constructor
    intro a c h
    cases a with
    | inl a => cases c <;> exact h
    | inr a =>
      cases c with
      | inl c => exact h
      | inr c =>
        rcases a with ⟨i,x⟩
        rcases c with ⟨j,y⟩
        exact ⟨h.1.symm,h.2.1.symm,M.mate_ne_symm h.2.2⟩
  loopless := by
    constructor
    intro a h; cases a with
    | inl a => exact h
    | inr a => exact h.2.1 rfl

instance (M:Model n s) : DecidableRel (M.graph b).Adj := fun a c => by
  change Decidable (Adj M a c)
  cases a <;> cases c <;> simp only [Adj] <;> infer_instance

@[simp] lemma adj_hubs (j k:Fin s) : ¬(M.graph b).Adj (.inl j) (.inl k) := id
@[simp] lemma adj_hub_block (j:Fin s) (i:Fin b) (x:Fin n) :
  (M.graph b).Adj (.inl j) (.inr (i,x)) ↔ M.port x=some j := Iff.rfl
@[simp] lemma adj_block_hub (j:Fin s) (i:Fin b) (x:Fin n) :
  (M.graph b).Adj (.inr (i,x)) (.inl j) ↔ M.port x=some j := Iff.rfl
@[simp] lemma adj_blocks (i j:Fin b) (x y:Fin n) :
  (M.graph b).Adj (.inr (i,x)) (.inr (j,y)) ↔ i=j ∧ x≠y ∧ M.mate x≠y := Iff.rfl

end Model

def tag : V b n s → Option (Fin b)
  | .inl _ => none
  | .inr (i,_) => some i

namespace Model
lemma tag_edge {v w:V b n s} {i j:Fin b} (hv: (M.graph b).Adj v w)
    (hi:tag v=some i) (hj:tag w=some j) : i=j := by
  cases v <;> cases w <;> simp [tag] at hi hj hv ⊢
  exact hi.symm.trans (hv.1.trans hj)

end Model

def blockEmb (i:Fin b) : Fin n ↪ V b n s :=
  ⟨fun x=>.inr (i,x),by intro x y h; simpa using h⟩

def hubEmb : Fin s ↪ V b n s := ⟨Sum.inl,Sum.inl_injective⟩

def pairEmb : Fin b × Fin n ↪ V b n s := ⟨Sum.inr,Sum.inr_injective⟩

lemma card_vertices : Fintype.card (V b n s)=s+b*n := by simp [V]

namespace Model
def inner (x:Fin n) : Finset (Fin n) := (univ.erase x).erase (M.mate x)
def ports (x:Fin n) : Finset (Fin s) := univ.filter (fun j=>M.port x=some j)
def portFiber (j:Fin s) : Finset (Fin n) := univ.filter (fun x=>M.port x=some j)

lemma neighbors_hub (j:Fin s) : (M.graph b).neighborFinset (.inl j)=
    (univ.product (M.portFiber j)).map pairEmb := by
  classical
  ext v
  cases v with
  | inl z => simp [pairEmb]
  | inr v => rcases v with ⟨i,x⟩; simp [pairEmb,portFiber]

lemma neighbors_block (i:Fin b) (x:Fin n) : (M.graph b).neighborFinset (.inr (i,x))=
    ((M.inner x).map (blockEmb i)) ∪ ((M.ports x).map hubEmb) := by
  classical
  ext v
  cases v with
  | inl j => simp [blockEmb,hubEmb,ports]
  | inr v =>
    rcases v with ⟨j,y⟩
    simp only [SimpleGraph.mem_neighborFinset,adj_blocks,Finset.mem_union,Finset.mem_map]
    constructor
    · rintro ⟨rfl,hx,hm⟩
      left
      exact ⟨y,by simp [inner,hx.symm,hm.symm],rfl⟩
    · rintro (⟨u,hu,he⟩|⟨q,hq,he⟩)
      · change Sum.inr (i,u)=Sum.inr (j,y) at he
        have e: (i,u)=(j,y):=Sum.inr.inj he
        have h1:i=j:=congrArg Prod.fst e
        have h2:u=y:=congrArg Prod.snd e
        subst j; subst y
        simp [inner] at hu
        exact ⟨rfl,Ne.symm hu.2,Ne.symm hu.1⟩
      · exact (Sum.inl_ne_inr he).elim

lemma disjoint_neighbors (i:Fin b) (x:Fin n) :
  Disjoint ((M.inner x).map (blockEmb (s:=s) i)) ((M.ports x).map (hubEmb (b:=b) (n:=n))) := by
  classical
  rw [Finset.disjoint_left]
  intro v hv hw
  obtain ⟨y,_,rfl⟩:=Finset.mem_map.mp hv
  obtain ⟨j,_,hj⟩:=Finset.mem_map.mp hw
  exact Sum.inl_ne_inr hj

lemma ports_card_none {x:Fin n} (h:M.port x=none) : (M.ports x).card=0 := by simp [ports,h]
lemma ports_card_some {x:Fin n} {j:Fin s} (h:M.port x=some j) : (M.ports x).card=1 := by
  have he:M.ports x={j}:=by ext v; simp [ports,h,eq_comm]
  simp [he]
lemma inner_card_fixed {x:Fin n} (h:M.mate x=x) : (M.inner x).card=n-1 := by simp [inner,h]
lemma inner_card_designated {x:Fin n} (h:M.mate x≠x) : (M.inner x).card=n-2 := by
  rw [inner,Finset.card_erase_of_mem (by simp [h]),Finset.card_erase_of_mem (mem_univ x)]
  simp; omega

lemma degree_hub (j:Fin s) : (M.graph b).degree (.inl j)=b*(M.portFiber j).card := by
  classical
  rw [←SimpleGraph.card_neighborFinset_eq_degree,neighbors_hub,Finset.card_map,Finset.product_eq_sprod,Finset.card_product]
  simp
lemma degree_block (hn:2≤n) (i:Fin b) (x:Fin n) : (M.graph b).degree (.inr (i,x))=n-1 := by
  classical
  rw [←SimpleGraph.card_neighborFinset_eq_degree,neighbors_block,Finset.card_union_of_disjoint (M.disjoint_neighbors i x),Finset.card_map,Finset.card_map]
  cases h:M.port x with
  | none =>
    have he:M.mate x=x:=by by_contra hn'; exact ((M.designated x).mpr hn') h
    rw [M.inner_card_fixed he,M.ports_card_none h]; simp
  | some j =>
    have he:M.mate x≠x:=(M.designated x).mp (by simp [h])
    rw [M.inner_card_designated he,M.ports_card_some h]; omega

end Model

/-- Literal regularity: every graph vertex has the same degree. -/
def Regular {A:Type*} [Fintype A] (G:SimpleGraph A) [DecidableRel G.Adj] (d:ℕ) : Prop := ∀ v,G.degree v=d

namespace Model
theorem regular (hn:2≤n) (h:∀ j:Fin s,b*(M.portFiber j).card=n-1) : Regular (M.graph b) (n-1) := by
  intro v; cases v with
  | inl j => rw [M.degree_hub]; exact h j
  | inr v => exact M.degree_block hn v.1 v.2

/-- One complete block minus a matching retains paths of length at most two
between its vertices whenever there is a third available vertex. -/
lemma inner_bridge {x y z:Fin n} (hxy:M.mate x=y) (hxz:x≠z) (hyz:y≠z) :
    M.mate x≠z ∧ M.mate z≠y := by
  constructor
  · rwa [hxy]
  · intro h
    have H:=congrArg M.mate h
    rw [M.inv,←hxy,M.inv] at H
    exact hxz H.symm
end Model
end Graffiti247
