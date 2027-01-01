module
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union

@[expose] public section
open Finset
namespace HubEq
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)

inductive Reach (S : Finset V) : V → V → Prop
  | refl {u : V} : u ∈ S → Reach S u u
  | tail {u v w : V} : Reach S u v → w ∈ S → G.Adj v w → Reach S u w

variable {G}
theorem Reach.start {S : Finset V} {u v : V} (h : Reach G S u v) : u∈S := by
  induction h with
  | refl hu => exact hu
  | tail _ _ _ ih => exact ih
theorem Reach.finish {S : Finset V} {u v : V} (h : Reach G S u v) : v∈S := by
  cases h with
  | refl hu => exact hu
  | tail _ hw _ => exact hw
theorem Reach.edge {S : Finset V} {u v : V} (hu : u∈S) (hv : v∈S) (h : G.Adj u v) :
    Reach G S u v := .tail (.refl hu) hv h
theorem Reach.trans {S : Finset V} {u v w : V}
    (h : Reach G S u v) (k : Reach G S v w) : Reach G S u w := by
  induction k with
  | refl _ => exact h
  | tail _ hw e ih => exact .tail ih hw e
theorem Reach.symm {S : Finset V} {u v : V} (h : Reach G S u v) : Reach G S v u := by
  induction h with
  | refl hu => exact .refl hu
  | tail h hw e ih => exact (Reach.edge hw h.finish e.symm).trans ih
theorem Reach.mono {S T : Finset V} {u v : V} (h : Reach G S u v) (hST : S⊆T) :
    Reach G T u v := by
  induction h with
  | refl hu => exact .refl (hST hu)
  | tail _ hw e ih => exact .tail ih (hST hw) e

def Conn (G : SimpleGraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ u∈S, ∀ v∈S, Reach G S u v
def Meets (G : SimpleGraph V) (x : V) (S : Finset V) : Prop := ∃ y∈S, G.Adj x y
def Dominates (G : SimpleGraph V) (S : Finset V) : Prop := ∀ x∉S, Meets G x S
def CD (G : SimpleGraph V) (S : Finset V) : Prop := Conn G S ∧ Dominates G S

def Hub (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x∉S, ∀ y∉S, x=y ∨ G.Adj x y ∨
    ∃ a∈S, ∃ b∈S, G.Adj x a ∧ Reach G S a b ∧ G.Adj y b
def CHub (G : SimpleGraph V) (S : Finset V) : Prop :=
  Hub G S ∧ (S=∅ ∨ Conn G S)

theorem meets_mono {x : V} {S T : Finset V} (h : Meets G x S) (hST : S⊆T) :
    Meets G x T := by
  obtain ⟨y,hy,he⟩ := h
  exact ⟨y,hST hy,he⟩

theorem conn_of_root {S : Finset V} {r : V} (hr : r∈S)
    (h : ∀ x∈S, Reach G S r x) : Conn G S :=
  ⟨⟨r,hr⟩, fun u hu v hv => (h u hu).symm.trans (h v hv)⟩

theorem conn_singleton (r : V) : Conn G {r} := by
  apply conn_of_root (r:=r) (by simp)
  intro x hx
  have : x=r := by simpa using hx
  subst x
  exact .refl (by simp)

theorem conn_insert {S : Finset V} {x : V} (h : Conn G S) (hx : Meets G x S) :
    Conn G (insert x S) := by
  obtain ⟨r,hr,e⟩ := hx
  apply conn_of_root (r:=r) (by simp [hr])
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact Reach.edge (by simp [hr]) (by simp) e.symm
  · exact (h.2 r hr y hy).mono (Finset.subset_insert _ _)

theorem conn_union_adj {S T : Finset V} {x y : V}
    (hS : Conn G S) (hT : Conn G T) (hx : x∈S) (hy : y∈T) (e : G.Adj x y) :
    Conn G (S∪T) := by
  apply conn_of_root (r:=x) (by simp [hx])
  intro z hz
  rcases mem_union.mp hz with hz | hz
  · exact (hS.2 x hx z hz).mono subset_union_left
  · exact (Reach.edge (by simp [hx]) (by simp [hy]) e).trans
      ((hT.2 y hy z hz).mono subset_union_right)

theorem cd_chub {S : Finset V} (h : CD G S) : CHub G S := by
  refine ⟨?_,Or.inr h.1⟩
  intro x hx y hy
  obtain ⟨a,ha,ea⟩ := h.2 x hx
  obtain ⟨b,hb,eb⟩ := h.2 y hy
  exact Or.inr (Or.inr ⟨a,ha,b,hb,ea,h.1.2 a ha b hb,eb⟩)

/-- An edge crosses any nontrivial cut of a connected induced graph. -/
theorem reach_cross {C S : Finset V} {a b : V} (h : Reach G C a b)
    (ha : a∈S) (hb : b∉S) : ∃ x∈S, ∃ y∈C, y∉S ∧ G.Adj x y := by
  induction h with
  | refl _ => contradiction
  | @tail v w h hw e ih =>
    by_cases hmid : v ∈ S
    · exact ⟨v,hmid,w,hw,hb,e⟩
    · exact ih hmid

theorem conn_cross {C S : Finset V} (hC : Conn G C) (hSC : S⊆C)
    (hS : S.Nonempty) (hproper : ∃ b∈C, b∉S) :
    ∃ x∈S, ∃ y∈C, y∉S ∧ G.Adj x y := by
  obtain ⟨a,ha⟩ := hS
  obtain ⟨b,hb,hbS⟩ := hproper
  exact reach_cross (hC.2 a (hSC ha) b hb) ha hbS

/-- Connectivity agrees with ordinary graph reachability on the finite vertex subset. -/
def restricted (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj u v := u∈S ∧ v∈S ∧ G.Adj u v
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.2.2⟩

theorem reach_restricted {S : Finset V} {x y : V} :
    Reach G S x y ↔ x∈S ∧ (restricted G S).Reachable x y := by
  constructor
  · intro h
    refine ⟨h.start,?_⟩
    induction h with
    | refl hx => exact .rfl
    | tail h hw e ih => exact ih.trans (SimpleGraph.Adj.reachable ⟨h.finish,hw,e⟩)
  · rintro ⟨hx,hy⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hy
    induction hy with
    | refl => exact .refl hx
    | tail _ e ih => exact .tail ih e.2.1 e.2.2

theorem reach_univ {x y : V} : Reach G univ x y ↔ G.Reachable x y := by
  rw [reach_restricted]
  have h : restricted G (univ : Finset V) = G := by ext a b; simp [restricted]
  simp [h]

theorem whole_conn (h : G.Connected) : Conn G (univ : Finset V) := by
  classical
  haveI := h.nonempty
  refine ⟨Finset.univ_nonempty, ?_⟩
  intro x hx y hy
  exact reach_univ.mpr (h x y)

end HubEq
