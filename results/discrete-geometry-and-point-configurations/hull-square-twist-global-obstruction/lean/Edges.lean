import Cover
import Mathlib.Data.Finset.Card

namespace SquareTwist

inductive MV | M | V deriving DecidableEq, Repr
structure Edge where
  a : ZP
  b : ZP
  deriving DecidableEq, Repr
structure Labeled where
  edge : Edge
  mv : MV
  deriving DecidableEq, Repr
structure Joined where
  full : Labeled
  split : Option ZP
  deriving DecidableEq, Repr

def canon (a b : ZP) : Edge :=
  if a.1<b.1 ∨ (a.1=b.1 ∧ a.2≤b.2) then ⟨a,b⟩ else ⟨b,a⟩
def labeled (a b : ZP) (m : MV) : Labeled := ⟨canon a b,m⟩
def addZ (p q : ZP) : ZP := (p.1+q.1,p.2+q.2)
def smulZ (k : ℤ) (p : ZP) : ZP := (k*p.1,k*p.2)

def center : Fin 4 → ZP := ![(5,5),(15,5),(5,15),(15,15)]
def radial : Fin 4 → ZP := ![(1,0),(0,1),(-1,0),(0,-1)]
def ccw (p : Fin 4) : Bool := p=0 || p=3
def diamondVertex (p i : Fin 4) : ZP := addZ (center p) (smulZ 4 (radial i))
def tangent (p i : Fin 4) : ZP := radial (if ccw p then i+1 else i+3)

/-- The three labeled segments at each diamond vertex in its own patch: the
next diamond edge, outward radial, and perpendicular tangential ray. -/
def patchSegment (p i : Fin 4) : Fin 3 → Labeled := ![
  labeled (diamondVertex p i) (diamondVertex p (i+1)) MV.M,
  labeled (diamondVertex p i) (addZ (center p) (smulZ 5 (radial i))) MV.M,
  labeled (diamondVertex p i) (addZ (diamondVertex p i) (smulZ 5 (tangent p i))) MV.V]

def patchPieces : List Labeled := (List.ofFn fun p : Fin 4 =>
  (List.ofFn fun i : Fin 4 => List.ofFn (patchSegment p i)).flatten).flatten

/-- All 40 creases with the actual continuation of eight straights across the
notional patch sides. `split` records their midpoint, not a crease vertex. -/
def crease : Fin 40 → Joined := ![
  ⟨⟨⟨(0,5),(1,5)⟩,MV.M⟩,none⟩,
  ⟨⟨⟨(0,9),(5,9)⟩,MV.V⟩,none⟩,
  ⟨⟨⟨(0,11),(5,11)⟩,MV.V⟩,none⟩,
  ⟨⟨⟨(0,15),(1,15)⟩,MV.M⟩,none⟩,
  ⟨⟨⟨(1,0),(1,5)⟩,MV.V⟩,none⟩,
  ⟨⟨⟨(1,5),(5,1)⟩,MV.M⟩,none⟩,
  ⟨⟨⟨(1,5),(5,9)⟩,MV.M⟩,none⟩,
  ⟨⟨⟨(1,15),(1,20)⟩,MV.V⟩,none⟩,
  ⟨⟨⟨(1,15),(5,11)⟩,MV.M⟩,none⟩,
  ⟨⟨⟨(1,15),(5,19)⟩,MV.M⟩,none⟩,
  ⟨⟨⟨(5,0),(5,1)⟩,MV.M⟩,none⟩,
  ⟨⟨⟨(5,1),(9,5)⟩,MV.M⟩,none⟩,
  ⟨⟨⟨(5,1),(15,1)⟩,MV.V⟩,some (10,1)⟩,
  ⟨⟨⟨(5,9),(5,11)⟩,MV.M⟩,some (5,10)⟩,
  ⟨⟨⟨(5,9),(9,5)⟩,MV.M⟩,none⟩,
  ⟨⟨⟨(5,11),(9,15)⟩,MV.M⟩,none⟩,
  ⟨⟨⟨(5,19),(5,20)⟩,MV.M⟩,none⟩,
  ⟨⟨⟨(5,19),(9,15)⟩,MV.M⟩,none⟩,
  ⟨⟨⟨(5,19),(15,19)⟩,MV.V⟩,some (10,19)⟩,
  ⟨⟨⟨(9,5),(9,15)⟩,MV.V⟩,some (9,10)⟩,
  ⟨⟨⟨(9,5),(11,5)⟩,MV.M⟩,some (10,5)⟩,
  ⟨⟨⟨(9,15),(11,15)⟩,MV.M⟩,some (10,15)⟩,
  ⟨⟨⟨(11,5),(11,15)⟩,MV.V⟩,some (11,10)⟩,
  ⟨⟨⟨(11,5),(15,1)⟩,MV.M⟩,none⟩,
  ⟨⟨⟨(11,5),(15,9)⟩,MV.M⟩,none⟩,
  ⟨⟨⟨(11,15),(15,11)⟩,MV.M⟩,none⟩,
  ⟨⟨⟨(11,15),(15,19)⟩,MV.M⟩,none⟩,
  ⟨⟨⟨(15,0),(15,1)⟩,MV.M⟩,none⟩,
  ⟨⟨⟨(15,1),(19,5)⟩,MV.M⟩,none⟩,
  ⟨⟨⟨(15,9),(15,11)⟩,MV.M⟩,some (15,10)⟩,
  ⟨⟨⟨(15,9),(19,5)⟩,MV.M⟩,none⟩,
  ⟨⟨⟨(15,9),(20,9)⟩,MV.V⟩,none⟩,
  ⟨⟨⟨(15,11),(19,15)⟩,MV.M⟩,none⟩,
  ⟨⟨⟨(15,11),(20,11)⟩,MV.V⟩,none⟩,
  ⟨⟨⟨(15,19),(15,20)⟩,MV.M⟩,none⟩,
  ⟨⟨⟨(15,19),(19,15)⟩,MV.M⟩,none⟩,
  ⟨⟨⟨(19,0),(19,5)⟩,MV.V⟩,none⟩,
  ⟨⟨⟨(19,5),(20,5)⟩,MV.M⟩,none⟩,
  ⟨⟨⟨(19,15),(19,20)⟩,MV.V⟩,none⟩,
  ⟨⟨⟨(19,15),(20,15)⟩,MV.M⟩,none⟩]

def boundary : Fin 20 → Edge := ![
  ⟨(0,0),(0,5)⟩,
  ⟨(0,0),(1,0)⟩,
  ⟨(0,5),(0,9)⟩,
  ⟨(0,9),(0,11)⟩,
  ⟨(0,11),(0,15)⟩,
  ⟨(0,15),(0,20)⟩,
  ⟨(0,20),(1,20)⟩,
  ⟨(1,0),(5,0)⟩,
  ⟨(1,20),(5,20)⟩,
  ⟨(5,0),(15,0)⟩,
  ⟨(5,20),(15,20)⟩,
  ⟨(15,0),(19,0)⟩,
  ⟨(15,20),(19,20)⟩,
  ⟨(19,0),(20,0)⟩,
  ⟨(19,20),(20,20)⟩,
  ⟨(20,0),(20,5)⟩,
  ⟨(20,5),(20,9)⟩,
  ⟨(20,9),(20,11)⟩,
  ⟨(20,11),(20,15)⟩,
  ⟨(20,15),(20,20)⟩]

def Joined.pieces (j : Joined) : List Labeled := match j.split with
  | none => [j.full]
  | some m => [labeled j.full.edge.a m j.full.mv,labeled m j.full.edge.b j.full.mv]

def joinedPieces : List Labeled := (List.ofFn fun i : Fin 40 => (crease i).pieces).flatten

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem exact_patch_joining : patchPieces.toFinset = joinedPieces.toFinset := by decide

/-- The geometric midpoint property for every true continuation. -/
lemma split_midpoint (i : Fin 40) : match (crease i).split with
  | none => True
  | some m => smulZ 2 m = addZ (crease i).full.edge.a (crease i).full.edge.b := by
  fin_cases i <;> first | trivial | rfl

def edgeSeg (e : Edge) (p : P) := seg (rp e.a) (rp e.b) p

def labeledUnion (L : List Labeled) (m : MV) (p : P) : Prop := ∃ e ∈ L, e.mv=m ∧ edgeSeg e.edge p

def foldedCreaseUnion (m : MV) (p : P) : Prop := ∃ i : Fin 40, (crease i).full.mv=m ∧ edgeSeg (crease i).full.edge p

lemma canon_segment (a b : ZP) (p : P) : edgeSeg (canon a b) p ↔ seg (rp a) (rp b) p := by
  unfold canon; split
  · rfl
  · exact seg_swap

lemma midpoint_segments (a b : P) (p : P) : seg a b p ↔ seg a (mix a b (1/2)) p ∨ seg (mix a b (1/2)) b p := by
  constructor
  · rintro ⟨t,ht,ht1,rfl⟩
    by_cases h : t≤1/2
    · left; refine ⟨2*t,by linarith,by linarith,Prod.ext ?_ ?_⟩ <;> simp [mix] <;> ring
    · right; refine ⟨2*t-1,by linarith,by linarith,Prod.ext ?_ ?_⟩ <;> simp [mix] <;> ring
  · rintro (⟨t,ht,ht1,rfl⟩|⟨t,ht,ht1,rfl⟩)
    · refine ⟨t/2,by linarith,by linarith,Prod.ext ?_ ?_⟩ <;> simp [mix] <;> ring
    · refine ⟨(1+t)/2,by linarith,by linarith,Prod.ext ?_ ?_⟩ <;> simp [mix] <;> ring

lemma midpoint_cast {a b m : ZP} (h : smulZ 2 m=addZ a b) : rp m=mix (rp a) (rp b) (1/2) := by
  have h1 : (2:ℤ)*m.1=a.1+b.1 := congrArg Prod.fst h
  have h2 : (2:ℤ)*m.2=a.2+b.2 := congrArg Prod.snd h
  have hc1 : (2:ℝ)*(m.1:ℝ)=(a.1:ℝ)+(b.1:ℝ) := by exact_mod_cast h1
  have hc2 : (2:ℝ)*(m.2:ℝ)=(a.2:ℝ)+(b.2:ℝ) := by exact_mod_cast h2
  apply Prod.ext <;> simp [rp,mix] <;> linarith

lemma pieces_same_union (j : Joined) (h : match j.split with
  | none=>True | some m=>smulZ 2 m=addZ j.full.edge.a j.full.edge.b) (m : MV) (p : P) :
  labeledUnion j.pieces m p ↔ j.full.mv=m ∧ edgeSeg j.full.edge p := by
  cases hs : j.split with
  | none => simp [Joined.pieces,hs,labeledUnion]
  | some x =>
    rw [hs] at h
    have hx := midpoint_cast h
    unfold labeledUnion Joined.pieces; rw [hs]
    simp [labeled,canon_segment,edgeSeg] -- simplify the two list memberships
    change ((j.full.mv=m ∧ seg (rp (canon j.full.edge.a x).a) (rp (canon j.full.edge.a x).b) p) ∨
      (j.full.mv=m ∧ seg (rp (canon x j.full.edge.b).a) (rp (canon x j.full.edge.b).b) p)) ↔
      j.full.mv=m ∧ seg (rp j.full.edge.a) (rp j.full.edge.b) p
    rw [show seg (rp (canon j.full.edge.a x).a) (rp (canon j.full.edge.a x).b) p ↔ seg (rp j.full.edge.a) (rp x) p from canon_segment _ _ _,
      show seg (rp (canon x j.full.edge.b).a) (rp (canon x j.full.edge.b).b) p ↔ seg (rp x) (rp j.full.edge.b) p from canon_segment _ _ _, hx]
    rw [midpoint_segments (rp j.full.edge.a) (rp j.full.edge.b) p]
    tauto

/-- The label-preserving physical union is exactly the patch construction, and
no patch boundary segment itself has been added. -/
theorem actual_patch_union (m : MV) (p : P) : labeledUnion patchPieces m p ↔ foldedCreaseUnion m p := by
  have he : labeledUnion patchPieces m p ↔ labeledUnion joinedPieces m p := by
    simp only [labeledUnion,←List.mem_toFinset,exact_patch_joining]
  rw [he]
  unfold labeledUnion joinedPieces foldedCreaseUnion
  constructor
  · rintro ⟨e,he,hlabel,hseg⟩
    obtain ⟨L,hL,hmem⟩ := List.mem_flatten.mp he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hL
    exact ⟨i,(pieces_same_union (crease i) (split_midpoint i) m p).mp ⟨e,hmem,hlabel,hseg⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨e,hmem,hl,hs⟩ := (pieces_same_union (crease i) (split_midpoint i) m p).mpr hi
    exact ⟨e,List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,hmem⟩,hl,hs⟩

def faceSide (f : Face) (i : Fin 4) : Edge := canon (faceQuad f i) (faceQuad f (i+1))
def allFaceSides : Finset Edge := ((List.ofFn fun f : Face => List.ofFn (faceSide f)).flatten).toFinset
def creaseEdges : Finset Edge := (List.ofFn fun i : Fin 40 => (crease i).full.edge).toFinset
def boundaryEdges : Finset Edge := (List.ofFn boundary).toFinset

/- Exactly the true creases and sheet edges bound the 25 polygons. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem all_sides_exact : allFaceSides = creaseEdges ∪ boundaryEdges := by decide

lemma crease_boundary_disjoint : Disjoint creaseEdges boundaryEdges := by decide

def adjFaces (e : Edge) : Finset Face := Finset.univ.filter (fun f => e ∈ (List.ofFn (faceSide f)).toFinset)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem crease_two_faces (i : Fin 40) : (adjFaces (crease i).full.edge).card=2 := by fin_cases i <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem boundary_one_face (i : Fin 20) : (adjFaces (boundary i)).card=1 := by fin_cases i <;> decide

end SquareTwist
