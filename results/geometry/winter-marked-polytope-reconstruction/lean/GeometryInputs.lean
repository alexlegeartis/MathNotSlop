import Linear
open scoped BigOperators
namespace Winter
noncomputable section

def FacetWithin {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (p : V → Pt d) (F G : Finset V) : Prop :=
  Face p F ∧ Face p G ∧ G ⊂ F ∧
  ∀ H, Face p H → G ⊂ H → H ⊆ F → H=F

/-- Winter 2023 v1 Th4.7, applied to corresponding faces. Intrinsic
    dimension and orthogonal projection of the competing mark to its affine
    hull give the same monotone conclusion for arbitrary ambient dimensions. -/
def WinterInteriorInput : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
    (p : V → Pt d) (q : V → Pt e) (F : Finset V),
    IsPoly p → IsPoly q → SameFaces p q → Face q F → RelIntZero q F →
    (∀ i ∈ F, ∀ j ∈ F, Edge q i j → d2 (q i) (q j) ≤ d2 (p i) (p j)) →
    (∀ i ∈ F, r2 (p i) ≤ r2 (q i)) →
    ∀ i ∈ F, ∀ j ∈ F, ip (p i) (p j)=ip (q i) (q j)

/-- Winter 2023 v1 Th4.11, facet case, likewise applied to corresponding faces. -/
def WinterFacetInput : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
    (p : V → Pt d) (q : V → Pt e) (F G : Finset V),
    IsPoly p → IsPoly q → SameFaces p q → FacetWithin q F G → RelIntZero q G →
    (∀ i ∈ F, ∀ j ∈ F, Edge q i j → d2 (q i) (q j) ≤ d2 (p i) (p j)) →
    (∀ i ∈ F, r2 (p i) ≤ r2 (q i)) →
    ∀ i ∈ F, ∀ j ∈ F, ip (p i) (p j)=ip (q i) (q j)

theorem face_univ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (p : V → Pt d) :
    Face p Finset.univ := by
  refine ⟨0,0,fun i => ?_⟩
  simp [ip]

theorem facetWithin_univ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    {p : V → Pt d} {G : Finset V} (h : Facet p G) : FacetWithin p Finset.univ G := by
  refine ⟨face_univ p,h.1,?_,fun H hH hsub _ => h.2.2 H hH hsub⟩
  exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,h.2.1⟩

theorem facet_iff {V : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
    {p : V → Pt d} {q : V → Pt e} (h : SameFaces p q) (F : Finset V) :
    Facet p F ↔ Facet q F := by
  constructor <;> rintro ⟨hf,hn,hm⟩
  · exact ⟨(h F).mp hf,hn,fun G hG => hm G ((h G).mpr hG)⟩
  · exact ⟨(h F).mpr hf,hn,fun G hG => hm G ((h G).mp hG)⟩

theorem ridge_iff {V : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
    {p : V → Pt d} {q : V → Pt e} (h : SameFaces p q) (F : Finset V) :
    Ridge p F ↔ Ridge q F := by
  constructor <;> rintro ⟨hf,hn,hu,hnot,hm⟩
  · exact ⟨(h F).mp hf,hn,hu,fun hg => hnot ((facet_iff h F).mpr hg),
      fun G hG hs ht => (facet_iff h G).mp (hm G ((h G).mpr hG) hs ht)⟩
  · exact ⟨(h F).mpr hf,hn,hu,fun hg => hnot ((facet_iff h F).mp hg),
      fun G hG hs ht => (facet_iff h G).mpr (hm G ((h G).mp hG) hs ht)⟩

def RidgePair {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (p : V → Pt d) (F : Finset V) (G : Bool → Finset V) : Prop :=
  G false ≠ G true ∧ (∀ b, Facet p (G b) ∧ F ⊂ G b) ∧
    (∀ H, Facet p H → F ⊆ H → ∃ b, H=G b) ∧ G false ∩ G true=F

theorem ridgePair_iff {V : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
    {p : V → Pt d} {q : V → Pt e} (h : SameFaces p q) (F : Finset V)
    (G : Bool → Finset V) : RidgePair p F G ↔ RidgePair q F G := by
  constructor <;> rintro ⟨hn,hb,hm,hi⟩
  · exact ⟨hn,fun b => ⟨(facet_iff h _).mp (hb b).1,(hb b).2⟩,
      fun H hH => hm H ((facet_iff h H).mpr hH),hi⟩
  · exact ⟨hn,fun b => ⟨(facet_iff h _).mpr (hb b).1,(hb b).2⟩,
      fun H hH => hm H ((facet_iff h H).mp hH),hi⟩

theorem facet_of_ridge {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    {p : V → Pt d} {F : Finset V} {G : Bool → Finset V}
    (hr : Ridge p F) (hp : RidgePair p F G) (b : Bool) : FacetWithin p (G b) F := by
  refine ⟨(hp.2.1 b).1.1,hr.1,(hp.2.1 b).2,?_⟩
  intro H hH hFH hHG
  by_contra hn
  have hHproper : H ≠ Finset.univ := by
    intro he
    rw [he] at hHG
    exact (hp.2.1 b).1.2.1 (Finset.Subset.antisymm (Finset.subset_univ _) hHG)
  have hfacet := hr.2.2.2.2 H hH hFH hHproper
  have hh := hfacet.2.2 (G b) (hp.2.1 b).1.1 (Finset.ssubset_iff_subset_ne.mpr ⟨hHG,hn⟩)
  exact (hp.2.1 b).1.2.1 hh

/-- Ordinary codimension-two link geometry, a two-dimensional wedge after
    quotienting by the span of the ridge. Each facet has one inward ray. -/
structure RidgeFrame {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (p : V → Pt d) (F : Finset V) (G : Bool → Finset V) where
  u : Bool → Pt d
  unit : ∀ b, r2 (u b)=1
  orth : ∀ b i, i ∈ F → ip (u b) (p i)=0
  notOpposite : 0 < r2 (u false+u true)
  w : Bool → V → V → ℝ
  lam : Bool → V → ℝ
  supp : ∀ b i, i ∈ G b → supported F (w b i)
  nonneg : ∀ b i, i ∈ G b → 0 ≤ lam b i
  positive : ∀ b i, i ∈ G b → i ∉ F → 0 < lam b i
  decomp : ∀ b i, i ∈ G b → p i=combo p (w b i)+sm (lam b i) (u b)
  span : ∀ i, ∃ (w : V → ℝ) (a b : ℝ), supported F w ∧
    p i=combo p w+sm a (u false)+sm b (u true)

/-- Standard ridge/link geometry in a convex polytope. -/
def RidgeStructureInput : Prop :=
  (∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
      (p : V → Pt d) (F : Finset V), IsPoly p → Ridge p F →
      ∃ G : Bool → Finset V, RidgePair p F G) ∧
  (∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
      (p : V → Pt d) (F : Finset V) (G : Bool → Finset V),
      IsPoly p → Ridge p F → RidgePair p F G → RelIntZero p F →
      Nonempty (RidgeFrame p F G))

/-- Each face, in particular each vertex, is the intersection of its
    containing facets (with the empty intersection interpreted as the whole polytope). -/
def VertexFacetsInput : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (p : V → Pt d), IsPoly p → ∀ i j,
      (∀ H, Facet p H → i ∈ H → j ∈ H) → i=j

/-- Relative interior characterization by supporting hyperplanes through zero. -/
def RelIntInput : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (p : V → Pt d), IsPoly p →
    (∀ a : Pt d, (∀ i, ip a (p i) ≤ 0) → ∀ i, ip a (p i)=0) →
    RelIntZero p Finset.univ

def AffineMember {V : Type} [Fintype V] {d : ℕ} (p : V → Pt d) (a : Pt d) : Prop :=
  ∃ w : V → ℝ, (∑ i, w i)=1 ∧ a=combo p w

def StrictVisibility {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (p : V → Pt d) (a : Pt d) (vis : Finset V → Prop) : Prop :=
  ∀ H, Facet p H → ∃ (n : Pt d) (c : ℝ),
    (∀ i, ip n (p i) ≤ c ∧ (i ∈ H ↔ ip n (p i)=c)) ∧
    (vis H → c < ip n a) ∧ (¬ vis H → ip n a < c)

def keep {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (p : V → Pt d) (vis : Finset V → Prop) : Finset V := by
  classical
  exact Finset.univ.filter (fun i => ∃ H, Facet p H ∧ ¬ vis H ∧ i ∈ H)

def extendPts {V : Type} {d : ℕ} {S : Finset V}
    (p : V → Pt d) (a : Pt d) : Option ↥S → Pt d
  | none => a
  | some i => p i.1

/-- General strict beneath-beyond face construction. Old surviving vertices
    lie on a nonvisible facet; all horizon and old face incidences depend only
    on the old face lattice and visible facet set, and apex neighbors lie on a
    visible facet. This composite interface is established from Preparata--Shamos
    Theorem 3.15 in BeneathBeyond.lean, rather than a terminal premise. -/
def BeneathBeyondInput : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
    (p : V → Pt d) (q : V → Pt e) (a : Pt d) (b : Pt e) (vis : Finset V → Prop),
    IsPoly p → IsPoly q → SameFaces p q →
    (∃ F, Ridge p F) →
    AffineMember p a → AffineMember q b →
    (∃ H, Facet p H ∧ vis H) →
    StrictVisibility p a vis → StrictVisibility q b vis →
    let S := keep p vis
    let P := @extendPts V d S p a
    let Q := @extendPts V e S q b
    IsPoly P ∧ IsPoly Q ∧ SameFaces P Q ∧
      (∀ i j : ↥S, Edge Q (some i) (some j) → Edge q i.1 j.1) ∧
      ∀ i : ↥S, (Edge Q none (some i) ∨ Edge Q (some i) none) →
        ∃ H, Facet q H ∧ vis H ∧ i.1 ∈ H

end
end Winter
