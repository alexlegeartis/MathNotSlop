import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Set Relation
namespace Czedli

/-- A simple bipartite incidence graph, on the disjoint union of the two
sides. The color map records precisely the source's i=0,1. -/
structure Graph (V : Type*) where
  color : V → Bool
  adj : V → V → Prop
  symm : ∀ {a b : V}, adj a b → adj b a
  flip : ∀ {a b : V}, adj a b → color b = !color a

namespace Graph
variable {V : Type*} (G : Graph V)

def side (c : Bool) : Set V := {x | G.color x = c}
def neigh (r : V) : Set V := {x | G.adj r x}
def N (S : Set V) : Set V := {y | ∃ x ∈ S, G.adj x y}
def common (c : Bool) (X : Set V) : Set V :=
  {y | G.color y = !c ∧ ∀ x ∈ X, G.adj x y}
def C0 (c : Bool) (X : Set V) : Set V :=
  G.common (!c) (G.common c X)

/-- An image of a map choosing one adjacent vertex for each x∈X.
Equivalently the source's surjection from X onto Y, with each edge in ρ. -/
def Selection (X Y : Set V) : Prop :=
  ∃ f : X → V, (∀ x : X, G.adj x.val (f x)) ∧ Set.range f = Y

/-- Exact bridge to the surjection definition on author PDF p3. -/
theorem selection_iff_surjection (X Y : Set V) :
    G.Selection X Y ↔ ∃ f : X → Y, Function.Surjective f ∧
      ∀ x : X, G.adj x.val (f x).val := by
  constructor
  · rintro ⟨f,hf,hY⟩
    let g : X → Y := fun x => ⟨f x,by rw [←hY]; exact ⟨x,rfl⟩⟩
    refine ⟨g,?_,hf⟩
    intro y
    have hy : y.val ∈ Set.range f := by rw [hY]; exact y.property
    obtain ⟨x,hx⟩ := hy
    exact ⟨x,Subtype.ext hx⟩
  · rintro ⟨g,hg,hg'⟩
    refine ⟨fun x => (g x).val,hg',?_⟩
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact (g x).property
    · intro hy
      obtain ⟨x,hx⟩ := hg ⟨y,hy⟩
      exact ⟨x,congrArg Subtype.val hx⟩

/-- Exact simultaneous recursion from Czédli (2007), equation (1).
The ambient single vertex type is only a disjoint-union representation. -/
def Cn : ℕ → Bool → Set V → Set V
  | 0, c, X => G.C0 c X
  | n+1, c, X =>
      {v | v ∈ Cn n c X ∧
        ∀ Y : Set V, G.Selection X Y → v ∈ G.N (Cn n (!c) Y)}

def C (c : Bool) (X : Set V) : Set V :=
  {v | ∀ n : ℕ, v ∈ G.Cn n c X}

def Subdirect : Prop := ∀ v : V, ∃ w : V, G.adj v w
def Reach (r x : V) : Prop := ReflTransGen G.adj r x
def Connected : Prop := ∀ r x : V, G.Reach r x

lemma neigh_side (r : V) : G.neigh r ⊆ G.side (!G.color r) :=
  fun _ h => G.flip h

lemma N_side {S : Set V} {c : Bool} (hS : S ⊆ G.side c) :
    G.N S ⊆ G.side (!c) := by
  rintro y ⟨x,hx,hxy⟩
  exact (G.flip hxy).trans (congrArg Bool.not (hS hx))

lemma N_mono {S T : Set V} (hST : S ⊆ T) : G.N S ⊆ G.N T := by
  rintro y ⟨x,hx,hxy⟩
  exact ⟨x,hST hx,hxy⟩

lemma common_side (c : Bool) (S : Set V) : G.common c S ⊆ G.side (!c) :=
  fun _ h => h.1

lemma cn_side (n : ℕ) (c : Bool) (X : Set V) : G.Cn n c X ⊆ G.side c := by
  induction n with
  | zero =>
    intro y hy
    have h := (G.common_side (!c) (G.common c X)) hy
    simpa [side] using h
  | succ n ih =>
    intro y hy
    exact ih hy.1

lemma C_side (c : Bool) (X : Set V) : G.C c X ⊆ G.side c :=
  fun _ h => G.cn_side 0 c X (h 0)

lemma selection_side {X Y : Set V} {c : Bool} (hX : X ⊆ G.side c)
    (hY : G.Selection X Y) : Y ⊆ G.side (!c) := by
  obtain ⟨f,hf,rfl⟩ := hY
  rintro y ⟨x,rfl⟩
  exact (G.flip (hf x)).trans (congrArg Bool.not (hX x.property))

/-- Extensivity proved for the exact source recursion, not assumed. -/
theorem cn_ext (n : ℕ) (c : Bool) (X : Set V) (hX : X ⊆ G.side c) :
    X ⊆ G.Cn n c X := by
  induction n generalizing c X with
  | zero =>
    intro x hx
    change G.color x = !(!c) ∧ _
    refine ⟨by simpa [side] using hX hx,?_⟩
    intro y hy
    exact G.symm (hy.2 x hx)
  | succ n ih =>
    intro x hx
    refine ⟨ih _ _ hX hx,?_⟩
    intro Y hY
    have hYs := G.selection_side hX hY
    obtain ⟨f,hf,hfY⟩ := hY
    have hy : f ⟨x,hx⟩ ∈ Y := by
      rw [←hfY]
      exact ⟨⟨x,hx⟩,rfl⟩
    exact ⟨f ⟨x,hx⟩,ih _ _ hYs hy,G.symm (hf ⟨x,hx⟩)⟩

theorem C_ext (c : Bool) (X : Set V) (hX : X ⊆ G.side c) : X ⊆ G.C c X :=
  fun _ hx n => G.cn_ext n c X hX hx

lemma cn_zero_subset (n : ℕ) (c : Bool) (X : Set V) : G.Cn n c X ⊆ G.C0 c X := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih => exact fun _ h => ih h.1

lemma C0_subset_neigh {r : V} {c : Bool} {X : Set V}
    (hr : G.color r = !c) (hX : X ⊆ G.neigh r) :
    G.C0 c X ⊆ G.neigh r := by
  intro v hv
  have hrc : r ∈ G.common c X := ⟨hr,fun x hx => G.symm (hX hx)⟩
  exact hv.2 r hrc

lemma c_of_subset_neigh {r : V} {c : Bool} {X : Set V}
    (hr : G.color r = !c) (hX : X ⊆ G.neigh r) :
    G.C c X ⊆ G.neigh r := fun _ h => G.C0_subset_neigh hr hX (h 0)

/-- Every neighborhood is C-closed on its actual color side. -/
theorem neigh_closed (r : V) : G.C (!G.color r) (G.neigh r) = G.neigh r := by
  apply Set.Subset.antisymm
  · exact G.c_of_subset_neigh (by simp) Subset.rfl
  · exact G.C_ext _ _ (G.neigh_side r)

def pair (a b : V) : Set V := {a,b}

lemma pair_subset {a b : V} {S : Set V} (ha : a ∈ S) (hb : b ∈ S) :
    pair a b ⊆ S := by
  intro x hx
  simp [pair] at hx
  rcases hx with rfl | rfl <;> assumption

/-- Exactly the source's three pair closures have empty intersection. -/
def Triangle : Prop :=
  ∃ (c : Bool) (a b d : V),
    a ∈ G.side c ∧ b ∈ G.side c ∧ d ∈ G.side c ∧
      (G.C c (pair a b) ∩ G.C c (pair a d) ∩ G.C c (pair b d)) = ∅

theorem triangle_distinct {c : Bool} {a b d : V}
    (ha : a ∈ G.side c) (hb : b ∈ G.side c) (hd : d ∈ G.side c)
    (h : (G.C c (pair a b) ∩ G.C c (pair a d) ∩ G.C c (pair b d)) = ∅) :
    a ≠ b ∧ a ≠ d ∧ b ≠ d := by
  have hab := G.C_ext c (pair a b) (pair_subset ha hb)
  have had := G.C_ext c (pair a d) (pair_subset ha hd)
  have hbd := G.C_ext c (pair b d) (pair_subset hb hd)
  constructor
  · intro he
    have hm : a ∈ G.C c (pair a b) ∩ G.C c (pair a d) ∩ G.C c (pair b d) :=
      ⟨⟨hab (by simp [pair]),had (by simp [pair])⟩,hbd (by simp [pair,he])⟩
    simpa [h] using hm
  · constructor
    · intro he
      have hm : a ∈ G.C c (pair a b) ∩ G.C c (pair a d) ∩ G.C c (pair b d) :=
        ⟨⟨hab (by simp [pair]),had (by simp [pair])⟩,hbd (by simp [pair,he])⟩
      simpa [h] using hm
    · intro he
      have hm : b ∈ G.C c (pair a b) ∩ G.C c (pair a d) ∩ G.C c (pair b d) :=
        ⟨⟨hab (by simp [pair]),had (by simp [pair,he])⟩,hbd (by simp [pair])⟩
      simpa [h] using hm

lemma common_of_no_triangle (h : ¬G.Triangle) {c : Bool} {a b d : V}
    (ha : a ∈ G.side c) (hb : b ∈ G.side c) (hd : d ∈ G.side c) :
    ∃ v, v ∈ G.C c (pair a b) ∧ v ∈ G.C c (pair a d) ∧ v ∈ G.C c (pair b d) := by
  classical
  by_contra! hn
  apply h
  refine ⟨c,a,b,d,ha,hb,hd,?_⟩
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact hn x hx.1.1 hx.1.2 hx.2
end Graph

#print axioms Graph.cn_ext
#print axioms Graph.neigh_closed
#print axioms Graph.triangle_distinct
#print axioms Graph.common_of_no_triangle
end Czedli
