import Rigid

namespace SquareTwist

abbrev CreaseID := Fin 40

/-- Actual adjacency, derived from the exact sides of the actual polygons. -/
def Adj (e : CreaseID) (u v : Face) : Prop := u≠v ∧
  u∈adjFaces (crease e).full.edge ∧ v∈adjFaces (crease e).full.edge
instance instAdjDec (e : CreaseID) (u v : Face) : Decidable (Adj e u v) := by unfold Adj; infer_instance
lemma Adj.symm {e u v} (h : Adj e u v) : Adj e v u := ⟨h.1.symm,h.2.2,h.2.1⟩

/-- Strict interior of the image of the specified actual open polygon. -/
def ImageOpen (F : Face→Affine) (f : Face) (p : P) : Prop := ∃ x : P, openQ (faceQuad f) x ∧ (F f).eval x=p

def Overlap (F : Face→Affine) (u v : Face) : Prop := ∃ p : P, ImageOpen F u p ∧ ImageOpen F v p
lemma Overlap.symm {F u v} (h : Overlap F u v) : Overlap F v u := by
  obtain ⟨p,hu,hv⟩ := h; exact ⟨p,hv,hu⟩

def TripleOverlap (F : Face→Affine) (u v t : Face) : Prop := ∃ p : P, ImageOpen F u p ∧ ImageOpen F v p ∧ ImageOpen F t p

def CreaseImageOpen (F : Face→Affine) (e : CreaseID) (u : Face) (p : P) : Prop :=
  ∃ x : P, edgeOpen (crease e).full.edge x ∧ (F u).eval x=p

/-- Strict intersection of the relative interior of a crease image with the
open image of a third polygon; this is the taco-tortilla overlap predicate. -/
def CreaseMeetsOpen (F : Face→Affine) (e : CreaseID) (u t : Face) : Prop :=
  ∃ p : P, CreaseImageOpen F e u p ∧ ImageOpen F t p

/-- The noncrossing flat-fold model's *necessary* conditions. These are imposed
on every actual crease and every appropriate overlapping face, not just the
five-face subconfiguration. A Boolean comparison is a value only on an overlap;
there is no assumed global total order, and no global ranks. Adjacent fully
folded faces agree on the shared crease, have opposite orientations, and take
M/V signs relative to the original front normal. The two choice conventions
for naming the sides are equivalent; here a mountain has the positive-normal
face above the reversed face. Taco-tortilla is the general facewise constraint
of Akitaya–Demaine–Ku, §3.2(4), together with antisymmetry §3.2(1). -/
structure NecessaryFold where
  maps : Face→Affine
  rigid : ∀ u, Rigid (maps u)
  agree_a : ∀ e u v, Adj e u v → (maps u).eval (rp (crease e).full.edge.a)=(maps v).eval (rp (crease e).full.edge.a)
  agree_b : ∀ e u v, Adj e u v → (maps u).eval (rp (crease e).full.edge.b)=(maps v).eval (rp (crease e).full.edge.b)
  opposite : ∀ e u v, Adj e u v → (maps v).det= -(maps u).det
  above : Face→Face→Bool
  antisymm : ∀ u v, u≠v → Overlap maps u v → above u v= !(above v u)
  taco : ∀ e u v t, Adj e u v → t≠u → t≠v → CreaseMeetsOpen maps e u t →
    Overlap maps u t → Overlap maps v t → above u t=above v t
  mv : ∀ e u v, Adj e u v → Overlap maps u v →
    (above u v=true ↔ (((maps u).det>0) ↔ (crease e).full.mv=MV.M))

lemma NecessaryFold.agree_open {F : NecessaryFold} {e u v} (h : Adj e u v) {p : P} (hp : edgeOpen (crease e).full.edge p) :
    (F.maps u).eval p=(F.maps v).eval p := by
  obtain ⟨t,_,_,rfl⟩ := hp
  rw [Affine.eval_mix,Affine.eval_mix,F.agree_a e u v h,F.agree_b e u v h]

/-- A stronger facewise global flat-fold state, with transitivity on common
triple overlaps and taco-taco parity on overlapping folded creases. The two
unused constraints are recorded to clarify that the proof refutes even the
weaker NecessaryFold model; unfolded-crease cases are vacuous (all M/V creases
are fully folded). -/
def sign (b : Bool) : ℤ := if b then 1 else -1

def SharedCreaseInterval (F : Face→Affine) (e f : CreaseID) (u w : Face) : Prop :=
  ∃ p q : P, p≠q ∧ CreaseImageOpen F e u p ∧ CreaseImageOpen F f w p ∧
    CreaseImageOpen F e u q ∧ CreaseImageOpen F f w q

def QuadOverlap (F : Face→Affine) (u v w z : Face) : Prop := ∃ p : P,
  ImageOpen F u p ∧ ImageOpen F v p ∧ ImageOpen F w p ∧ ImageOpen F z p

structure GlobalFacewiseFold extends NecessaryFold where
  transitive : ∀ u v t, u≠v → v≠t → u≠t → TripleOverlap maps u v t →
    above u v=true → above v t=true → above u t=true
  taco_taco : ∀ e f u v w z, e≠f → Adj e u v → Adj f w z →
    u≠w → u≠z → v≠w → v≠z → SharedCreaseInterval maps e f u w → QuadOverlap maps u v w z →
    (sign (above u w)+sign (above v w)+sign (above u z)+sign (above v z))%4=0

end SquareTwist
