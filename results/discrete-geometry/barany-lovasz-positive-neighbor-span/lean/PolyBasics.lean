import Support
import Incidence
import Exhaust
noncomputable section
open Set
namespace BL
/-- Affine real-valued functions on the actual three-dimensional coordinate space. -/
def Aff (f : Space→ℝ) : Prop := ∀ p q : Space, ∀ a b : ℝ, a+b=1 → f (a • p+b • q)=a*f p+b*f q
def Exposed {V : Type*} (p : V→Space) (S : Set V) : Prop :=
    ∃ f : Space→ℝ, Aff f ∧ ∀ v, f (p v)≤0 ∧ (f (p v)=0 ↔ v∈S)
def EEdge {V : Type*} (p : V→Space) (v w : V) : Prop := v≠w ∧ Exposed p ({v,w}:Set V)
def det2 (a b c d : ℝ) : ℝ := a*d-b*c
def det3 (a b c d e f g h i : ℝ) : ℝ := a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
/-- Noncollinearity tested by any two affine coordinates. -/
def NC {V : Type*} (p : V→Space) (S : Set V) : Prop :=
  ∃ x∈S, ∃ y∈S, ∃ z∈S, ∃ f g : Space→ℝ, Aff f ∧ Aff g ∧
    det2 (f (p y)-f (p x)) (g (p y)-g (p x)) (f (p z)-f (p x)) (g (p z)-g (p x))≠0
def EFacet {V : Type*} (p : V→Space) (S : Set V) : Prop := S≠univ ∧ Exposed p S ∧ NC p S
/-- A nonzero affine three-coordinate determinant witnesses full dimension. -/
def Full {V : Type*} (p : V→Space) : Prop :=
  ∃ x y z w : V, ∃ f g h : Space→ℝ, Aff f ∧ Aff g ∧ Aff h ∧
    det3 (f (p y)-f (p x)) (g (p y)-g (p x)) (h (p y)-h (p x))
      (f (p z)-f (p x)) (g (p z)-g (p x)) (h (p z)-h (p x))
      (f (p w)-f (p x)) (g (p w)-g (p x)) (h (p w)-h (p x))≠0
lemma exposed_inter {V : Type*} {p : V→Space} {S T : Set V} (hS : Exposed p S) (hT : Exposed p T) : Exposed p (S∩T) := by
  obtain ⟨f,hf,H⟩ := hS; obtain ⟨g,hg,G⟩ := hT
  refine ⟨fun x=>f x+g x,?_ ,?_⟩
  · intro p q a b hab; dsimp; rw [hf p q a b hab,hg p q a b hab]; ring
  · intro v; refine ⟨by linarith [(H v).1,(G v).1],?_⟩
    simp only [Set.mem_inter_iff,←(H v).2,←(G v).2]
    constructor
    · intro he; constructor <;> linarith [(H v).1,(G v).1]
    · rintro ⟨h1,h2⟩; rw [h1,h2,add_zero]
lemma exposed_inj {V : Type*} {p : V→Space} (h : ∀ v, Exposed p ({v}:Set V)) : Function.Injective p := by
  intro v w he
  obtain ⟨f,_,H⟩ := h v
  have h0 := (H v).2.mpr (Set.mem_singleton v)
  rw [he] at h0
  exact ((H w).2.mp h0).symm
lemma edge_symm {V : Type*} {p : V→Space} {v w : V} (h : EEdge p v w) : EEdge p w v := by
  exact ⟨h.1.symm,by simpa [Set.pair_comm] using h.2⟩
/-- Generic classical finite convex-polytope facts (not any special realization).
For a full-dimensional hull with every input point an exposed vertex: every edge
is in a facet, exactly two facets meet at each ridge, facet graph connected, and
within a polygonal facet a vertex has at most two incident edges. -/
structure PolyFacts {V : Type*} (p : V→Space) : Prop where
  covered : ∀ v w, EEdge p v w → ∃ S : Set V, EFacet p S ∧ v∈S ∧ w∈S
  two : ∀ S T U : Set V, EFacet p S → EFacet p T → EFacet p U → S≠T →
    ∀ v w, EEdge p v w → v∈S → w∈S → v∈T → w∈T → v∈U → w∈U → U=S ∨ U=T
  connected : ∀ S T : {S : Set V // EFacet p S},
    Relation.ReflTransGen (fun S T : {S : Set V // EFacet p S} =>
      ∃ v w, EEdge p v w ∧ v∈S.val ∧ w∈S.val ∧ v∈T.val ∧ w∈T.val) S T
  polygon_degree : ∀ S : Set V, EFacet p S → ∀ v w x y : V,
    v∈S → w∈S → x∈S → y∈S → EEdge p v w → EEdge p v x → EEdge p v y → w≠x → y=w ∨ y=x
/-- Exact general geometric input only. See CROSSWALK: faces of polytopes,
facet graph of the dual and polygon graph cycle. -/
def ClassicalPolyFacts : Prop := ∀ (V : Type) [Fintype V], ∀ p : V→Space, Full p →
    (∀ v, Exposed p ({v}:Set V)) → PolyFacts p
end BL
