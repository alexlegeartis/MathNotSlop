import Context

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Set
namespace Czedli
namespace Graph
variable {V : Type*} (G : Graph V)

/-- Sidewise ternary majority operation preserving the incidence
relation; no symmetry on three distinct inputs is assumed. -/
structure Majority where
  m : V → V → V → V
  same : ∀ (c : Bool) (a b d : V),
    G.color a = c → G.color b = c → G.color d = c → G.color (m a b d) = c
  id12 : ∀ a b : V, G.color a = G.color b → m a a b = a
  id13 : ∀ a b : V, G.color a = G.color b → m a b a = a
  id23 : ∀ a b : V, G.color a = G.color b → m b a a = a
  preserves : ∀ (c : Bool) (a b d x y z : V),
    G.color a = c → G.color b = c → G.color d = c →
    G.adj a x → G.adj b y → G.adj d z → G.adj (m a b d) (m x y z)

/-- Permuting argument slots preserves majority and compatibility.
Used to derive all three closures without assuming m is symmetric. -/
def Majority.swap23 (M : G.Majority) : G.Majority where
  m a b d := M.m a d b
  same c a b d ha hb hd := M.same c a d b ha hd hb
  id12 a b h := M.id13 a b h
  id13 a b h := M.id12 a b h
  id23 a b h := M.id23 a b h
  preserves c a b d x y z ha hb hd hax hby hdz := M.preserves c a d b x z y ha hd hb hax hdz hby

def Majority.rotate (M : G.Majority) : G.Majority where
  m a b d := M.m d a b
  same c a b d ha hb hd := M.same c d a b hd ha hb
  id12 a b h := M.id23 a b h
  id13 a b h := M.id12 a b h
  id23 a b h := M.id13 a b h
  preserves c a b d x y z ha hb hd hax hby hdz := M.preserves c d a b z x y hd ha hb hdz hax hby

lemma left_pair (a b : V) : a ∈ pair a b := by simp [pair]
lemma right_pair (a b : V) : b ∈ pair a b := by simp [pair]

lemma range_pair {a b : V} (f : pair a b → V) :
    Set.range f = pair (f ⟨a,left_pair a b⟩) (f ⟨b,right_pair a b⟩) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    have hx : x.val = a ∨ x.val = b := by simpa [pair] using x.property
    rcases hx with hx | hx
    · have he : x = ⟨a,left_pair a b⟩ := Subtype.ext hx
      rw [he]
      exact left_pair _ _
    · have he : x = ⟨b,right_pair a b⟩ := Subtype.ext hx
      rw [he]
      exact right_pair _ _
  · intro x hx
    simp [pair] at hx
    rcases hx with rfl | rfl
    · exact ⟨⟨a,left_pair a b⟩,rfl⟩
    · exact ⟨⟨b,right_pair a b⟩,rfl⟩

/-- The source's Proposition 3, ternary case: at EVERY closure stage
the majority value is in the closure of the first two arguments. -/
theorem majority_cn (M : G.Majority) (hs : G.Subdirect) (n : ℕ) (c : Bool)
    (a b d : V) (ha : G.color a = c) (hb : G.color b = c) (hd : G.color d = c) :
    M.m a b d ∈ G.Cn n c (pair a b) := by
  induction n generalizing c a b d with
  | zero =>
    change G.color (M.m a b d) = !(!c) ∧ _
    refine ⟨by simpa using M.same c a b d ha hb hd,?_⟩
    intro y hy
    obtain ⟨z,hz⟩ := hs d
    have hay : G.adj a y := hy.2 a (left_pair a b)
    have hby : G.adj b y := hy.2 b (right_pair a b)
    have hcol : G.color y = G.color z :=
      hy.1.trans ((G.flip hz).trans (congrArg Bool.not hd)).symm
    have hm := M.preserves c a b d y y z ha hb hd hay hby hz
    rw [M.id12 y z hcol] at hm
    exact G.symm hm
  | succ n ih =>
    refine ⟨ih c a b d ha hb hd,?_⟩
    intro Y hY
    obtain ⟨f,hf,hfY⟩ := hY
    let x := f ⟨a,left_pair a b⟩
    let y := f ⟨b,right_pair a b⟩
    have he : Y = pair x y := hfY.symm.trans (range_pair f)
    obtain ⟨z,hz⟩ := hs d
    have hax : G.adj a x := hf ⟨a,left_pair a b⟩
    have hby : G.adj b y := hf ⟨b,right_pair a b⟩
    have hx : G.color x = !c := (G.flip hax).trans (congrArg Bool.not ha)
    have hy : G.color y = !c := (G.flip hby).trans (congrArg Bool.not hb)
    have hzcol : G.color z = !c := (G.flip hz).trans (congrArg Bool.not hd)
    have hm : M.m x y z ∈ G.Cn n (!c) Y := he.symm ▸ ih (!c) x y z hx hy hzcol
    refine ⟨M.m x y z,hm,?_⟩
    exact G.symm (M.preserves c a b d x y z ha hb hd hax hby hz)

theorem majority_C (M : G.Majority) (hs : G.Subdirect) (c : Bool)
    (a b d : V) (ha : G.color a = c) (hb : G.color b = c) (hd : G.color d = c) :
    M.m a b d ∈ G.C c (pair a b) ∩ G.C c (pair a d) ∩ G.C c (pair b d) := by
  refine ⟨⟨fun n => G.majority_cn M hs n c a b d ha hb hd,?_⟩,?_⟩
  · intro n
    exact G.majority_cn (Majority.swap23 G M) hs n c a d b ha hd hb
  · intro n
    exact G.majority_cn (Majority.rotate G M) hs n c b d a hb hd ha

theorem majority_no_triangle (M : G.Majority) (hs : G.Subdirect) : ¬G.Triangle := by
  rintro ⟨c,a,b,d,ha,hb,hd,he⟩
  have h := G.majority_C M hs c a b d ha hb hd
  simpa [he] using h

/-- Consequence of the new local theorem: all opposite-color pairs in
the same component of a uniform subdirect majority graph are adjacent. -/
theorem majority_complete_components [Fintype V] (M : G.Majority)
    (hs : G.Subdirect) (hu : G.Uniform)
    {r s : V} (hr : G.Reach r s) (hc : G.color s = !G.color r) : G.adj r s := by
  classical
  by_contra hn
  exact G.majority_no_triangle M hs (G.local_triangle hs hu hr hc hn)

end Graph

#print axioms Graph.majority_cn
#print axioms Graph.majority_C
#print axioms Graph.majority_no_triangle
#print axioms Graph.majority_complete_components
end Czedli
