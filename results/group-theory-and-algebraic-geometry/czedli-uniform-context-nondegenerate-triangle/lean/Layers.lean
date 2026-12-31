import Core

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Set Relation
namespace Czedli

variable {V : Type*}

def fs [Fintype V] (S : Set V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => x ∈ S)

@[simp] lemma mem_fs [Fintype V] {S : Set V} {x : V} : x ∈ fs S ↔ x ∈ S := by
  classical
  simp [fs]

lemma fs_mono [Fintype V] {S T : Set V} (h : S ⊆ T) : fs S ⊆ fs T := by
  intro x hx
  exact mem_fs.mpr (h (mem_fs.mp hx))

lemma fs_inj [Fintype V] {S T : Set V} (h : fs S = fs T) : S = T := by
  ext x
  rw [←mem_fs, h, mem_fs]

def cardSet [Fintype V] (S : Set V) : ℕ := (fs S).card
lemma cardSet_le [Fintype V] (S : Set V) : cardSet S ≤ Fintype.card V :=
  Finset.card_le_univ (fs S)

lemma cardSet_lt [Fintype V] {S T : Set V} (h : S ⊆ T) (hne : S ≠ T) :
    cardSet S < cardSet T := by
  classical
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨fs_mono h,fun he => hne (fs_inj he)⟩)

namespace Graph
variable (G : Graph V)

def degree [Fintype V] (v : V) : ℕ := cardSet (G.neigh v)
def Uniform [Fintype V] : Prop :=
  ∀ a b : V, G.color a = G.color b → G.degree a = G.degree b

lemma twins_of_subset [Fintype V] (hu : G.Uniform) {a b : V}
    (hc : G.color a = G.color b) (h : G.neigh a ⊆ G.neigh b) :
    G.neigh a = G.neigh b := by
  classical
  apply fs_inj
  apply Finset.eq_of_subset_of_card_le (fs_mono h)
  exact (hu a b hc).ge

/-- These are the successive closed parity layers; starting with N(r)
avoids a separate twin-class/distance/stabilization argument for C. -/
def layer (r : V) : ℕ → Set V
  | 0 => G.neigh r
  | n+1 => G.N (layer r n)

def layerColor (r : V) : ℕ → Bool
  | 0 => !G.color r
  | n+1 => !(layerColor r n)

lemma layer_side (r : V) (n : ℕ) : G.layer r n ⊆ G.side (G.layerColor r n) := by
  induction n with
  | zero => exact G.neigh_side r
  | succ n ih => exact G.N_side ih

lemma layer_nonempty (hs : G.Subdirect) (r : V) (n : ℕ) : (G.layer r n).Nonempty := by
  induction n with
  | zero =>
    obtain ⟨w,hw⟩ := hs r
    exact ⟨w,hw⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy⟩ := hs x
    exact ⟨y,x,hx,hy⟩

lemma layer_reachable (r : V) (n : ℕ) : ∀ x ∈ G.layer r n, G.Reach r x := by
  induction n with
  | zero => exact fun x hx => ReflTransGen.single hx
  | succ n ih =>
    rintro y ⟨x,hx,hxy⟩
    exact (ih x hx).tail hxy

lemma reach_symm {a b : V} (h : G.Reach a b) : G.Reach b a := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail hab hbc ih => exact (ReflTransGen.single (G.symm hbc)).trans ih

lemma reach_closed {S : Set V} (hS : ∀ {a b : V}, a ∈ S → G.adj a b → b ∈ S)
    {a b : V} (h : G.Reach a b) (ha : a ∈ S) : b ∈ S := by
  induction h with
  | refl => exact ha
  | tail hab hbc ih => exact hS ih hbc

lemma layer_pad (hs : G.Subdirect) (r : V) (n : ℕ) :
    G.layer r n ⊆ G.layer r (n+2) := by
  intro x hx
  obtain ⟨y,hy⟩ := hs x
  exact ⟨y,⟨x,hx,hy⟩,G.symm hy⟩

/-- Stronger stagewise inclusion: for every X contained in layer n,
already the nth closure stage is confined to that layer. The source
uses final-closure stabilization; this direct induction needs neither
simultaneous stabilization nor the abstract idempotence lemma. -/
theorem stage_layer (r : V) (n : ℕ) (X : Set V) (hX : X ⊆ G.layer r n) :
    G.Cn n (G.layerColor r n) X ⊆ G.layer r n := by
  induction n generalizing X with
  | zero =>
    exact G.C0_subset_neigh (by simp [layerColor]) hX
  | succ n ih =>
    intro v hv
    have hf0 : ∀ x : X, ∃ y ∈ G.layer r n, G.adj x.val y := by
      intro x
      obtain ⟨y,hy,hyx⟩ := hX x.property
      exact ⟨y,hy,G.symm hyx⟩
    let f : X → V := fun x => Classical.choose (hf0 x)
    have hf (x : X) : f x ∈ G.layer r n ∧ G.adj x.val (f x) :=
      Classical.choose_spec (hf0 x)
    let Y : Set V := Set.range f
    have hsel : G.Selection X Y := ⟨f,fun x => (hf x).2,rfl⟩
    have hY : Y ⊆ G.layer r n := by
      rintro _ ⟨x,rfl⟩
      exact (hf x).1
    obtain ⟨y,hy,hyv⟩ := hv.2 Y hsel
    have hy' : y ∈ G.Cn n (G.layerColor r n) Y := by
      simpa [layerColor] using hy
    exact ⟨y,ih Y hY hy',hyv⟩

theorem C_layer_subsets (r : V) (n : ℕ) (X : Set V) (hX : X ⊆ G.layer r n) :
    G.C (G.layerColor r n) X ⊆ G.layer r n :=
  fun _ hv => G.stage_layer r n X hX (hv n)

theorem layer_closed (r : V) (n : ℕ) :
    G.C (G.layerColor r n) (G.layer r n) = G.layer r n :=
  Set.Subset.antisymm (G.C_layer_subsets r n _ Subset.rfl)
    (G.C_ext _ _ (G.layer_side r n))

/-- Membership in a layer is unchanged on twin vertices (equal open
neighborhoods), including the initial layer N(r). -/
lemma layer_twin (r : V) (n : ℕ) {a b : V} (ht : G.neigh a = G.neigh b)
    (ha : a ∈ G.layer r n) : b ∈ G.layer r n := by
  have htrans : ∀ x : V, G.adj x a → G.adj x b := by
    intro x hxa
    have h : x ∈ G.neigh a := G.symm hxa
    rw [ht] at h
    exact G.symm h
  cases n with
  | zero => exact htrans r ha
  | succ n =>
    obtain ⟨x,hx,hxa⟩ := ha
    exact ⟨x,hx,htrans x hxa⟩

/-- Finite stabilization of the *neighborhood layers*, not of Cn. -/
lemma layer_stable [Fintype V] (hs : G.Subdirect) (r : V) :
    ∃ n : ℕ, G.layer r n = G.layer r (n+2) := by
  classical
  by_contra! hn
  have hstep : ∀ k : ℕ, cardSet (G.layer r (2*k)) < cardSet (G.layer r (2*(k+1))) := by
    intro k
    have he : 2*(k+1) = 2*k+2 := by omega
    rw [he]
    exact cardSet_lt (G.layer_pad hs r (2*k)) (hn (2*k))
  have hcard : ∀ k : ℕ, k ≤ cardSet (G.layer r (2*k)) := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hh := hstep k
      omega
  have hA := hcard (Fintype.card V+1)
  have hB := cardSet_le (G.layer r (2*(Fintype.card V+1)))
  omega

/-- The color side of r's connected component, rather than an assumed
connected ambient graph. This stronger scope is useful for congruences. -/
def FullWithin (r : V) (n : ℕ) : Prop :=
  ∀ x : V, G.Reach r x → x ∈ G.side (G.layerColor r n) → x ∈ G.layer r n

lemma exists_full [Fintype V] (hs : G.Subdirect) (r : V) :
    ∃ n : ℕ, G.FullWithin r n := by
  obtain ⟨n,he⟩ := G.layer_stable hs r
  let S := G.layer r n ∪ G.layer r (n+1)
  have hclosed : ∀ {a b : V}, a ∈ S → G.adj a b → b ∈ S := by
    intro a b ha hab
    rcases ha with ha | ha
    · exact Or.inr ⟨a,ha,hab⟩
    · apply Or.inl
      rw [he]
      exact ⟨a,ha,hab⟩
  obtain ⟨a,ha⟩ := G.layer_nonempty hs r n
  have hr : r ∈ S := G.reach_closed hclosed
    (G.reach_symm (G.layer_reachable r n a ha)) (Or.inl ha)
  refine ⟨n,?_⟩
  intro x hx hc
  have hxS : x ∈ S := G.reach_closed hclosed hx hr
  rcases hxS with hxS | hxS
  · exact hxS
  · have ho := G.layer_side r (n+1) hxS
    change G.color x = G.layerColor r n at hc
    change G.color x = !(G.layerColor r n) at ho
    have hbad := hc.symm.trans ho
    cases G.layerColor r n <;> simp at hbad

end Graph

#print axioms Graph.stage_layer
#print axioms Graph.layer_closed
#print axioms Graph.layer_stable
#print axioms Graph.exists_full
end Czedli
