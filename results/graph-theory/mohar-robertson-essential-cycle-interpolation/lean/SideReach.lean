import Surface
namespace Interp
open Relation Finset
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph V E} (R : Rotation G) (C : Circle G)
lemma alongList {v : V} (hv : v ∉ C.sites) {a : Dart E} {L : List (Dart E)}
    (h : R.lists v = a::L) : ∀ b ∈ a::L, EqvGen (sideArc R C) a b := by
  have walk : ∀ (T : List (Dart E)) (u : Dart E) (P : List (Dart E)),
      R.lists v = P ++ u::T → ∀ b ∈ u::T, EqvGen (sideArc R C) u b := by
    intro T
    induction T with
    | nil =>
      intro u P _ b hb
      have : b=u := by simpa using hb
      subst b; exact .refl _
    | cons w T ih =>
      intro u P hp b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact .refl _
      have hu := ((R.valid v).2 u).mp (by rw [hp]; simp)
      have hn : u.1 ∉ C.edges := fun he => hv (hu ▸ C.site u he)
      have hu' : revD (revD u) = u := by cases u; simp [revD]
      have arc : faceArc R (revD u) w := by
        unfold faceArc
        rw [hu',hu]
        exact ⟨P,w::T,hp,rfl⟩
      exact .trans _ _ _ (.rel _ _ (Or.inr ⟨hn,rfl⟩))
        (.trans _ _ _ (.rel _ _ (Or.inl arc)) (ih w (P++[u]) (by simpa using hp) b hb))
  exact walk L a [] h
lemma atVertex {x y : Dart E} (h : G.atv x = G.atv y) (hx : G.atv x ∉ C.sites) :
    EqvGen (sideArc R C) x y := by
  have a := ((R.valid (G.atv x)).2 x).mpr rfl
  have b := ((R.valid (G.atv x)).2 y).mpr h.symm
  cases e : R.lists (G.atv x) with
  | nil => simp [e] at a
  | cons d L =>
    rw [e] at a b
    exact .trans _ _ _ (.symm _ _ (alongList R C hx e x a)) (alongList R C hx e y b)
lemma cut_disjoint (d e : Dart E) (hne : sideD R C d ≠ sideD R C e)
    (D : Circle G) (hd : Disjoint C.sites D.sites) :
    Disjoint (sideV R C d) D.sites ∨ Disjoint (sideV R C e) D.sites := by
  classical
  by_contra! bad
  obtain ⟨x,hx,dx⟩ := Finset.not_disjoint_iff.mp bad.1
  obtain ⟨y,hy,dy⟩ := Finset.not_disjoint_iff.mp bad.2
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  have away {v} (h : v ∈ D.sites) : v ∉ C.sites := fun t => Finset.disjoint_left.mp hd t h
  have path : ∀ z, ReflTransGen (adjacentBy G D.edges) (G.atv a) z →
      ∀ t, G.atv t = z → EqvGen (sideArc R C) a t := by
    intro z hz
    induction hz with
    | refl => intro t ht; exact atVertex R C ht.symm (away dx)
    | tail _ edge ih =>
      obtain ⟨f,hf,s,hu,hv⟩ := edge
      have hs := away (D.site (f,s) hf)
      have hn : f ∉ C.edges := fun h => hs (C.site (f,s) h)
      intro t ht
      exact .trans _ _ _ (ih (f,s) hu) (.trans _ (f,!s) _ (.rel _ _ (Or.inr ⟨hn,rfl⟩))
        (atVertex R C (x:=(f,!s)) (hv.trans ht.symm) (away (D.site (f,!s) hf))))
  have de : EqvGen (sideArc R C) d e := .trans _ _ _ ((orbitD_mem _ _ _).mp ha)
    (.trans _ _ _ (path _ (D.connected _ dx _ dy) b rfl) (.symm _ _ ((orbitD_mem _ _ _).mp hb)))
  apply hne
  ext t
  simp only [sideD,orbitD_mem]
  exact ⟨fun h => .trans _ _ _ (.symm _ _ de) h,fun h => .trans _ _ _ de h⟩
end Interp
