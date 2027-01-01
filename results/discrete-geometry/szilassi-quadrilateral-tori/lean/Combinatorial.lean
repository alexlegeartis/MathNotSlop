import Core

open Finset Set Function Topology
namespace Szilassi

def shift {n:ℕ} (i:Fin n) (k:ℕ) : Fin n :=
  ⟨(i.val+k)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def corners {n:ℕ} (i:Fin n) : Fin 4→Fin n :=
  ![i,shift i 1,shift i 4,shift i 3]

def face {n:ℕ} (i:Fin n) : Finset (Fin n) :=
  Finset.univ.image (corners i)

def splitFace {n:ℕ} (i:Fin n) (bit side:Bool) : Tri n :=
  if bit then
    if side then (corners i 1,corners i 3,corners i 0)
    else (corners i 1,corners i 2,corners i 3)
  else
    if side then (corners i 0,corners i 2,corners i 3)
    else (corners i 0,corners i 1,corners i 2)

def splitFaces {n:ℕ} (bits:Fin n→Bool) (k:Fin (2*n)) : Tri n :=
  let i:Fin n := ⟨k.val/2,by omega⟩
  splitFace i (bits i) (k.val%2=1)

def firstTri {n:ℕ} (i:Fin n) : Fin (2*n) := ⟨2*i.val,by omega⟩
def secondTri {n:ℕ} (i:Fin n) : Fin (2*n) := ⟨2*i.val+1,by omega⟩
def diagonal {n:ℕ} (i:Fin n) (bit:Bool) : Finset (Fin n) :=
  if bit then {corners i 1,corners i 3} else {corners i 0,corners i 2}

def quadEdges {n:ℕ} (i:Fin n) : Finset (Finset (Fin n)) :=
  {{corners i 0,corners i 1},{corners i 1,corners i 2},
    {corners i 2,corners i 3},{corners i 3,corners i 0}}

def allQuadEdges (n:ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.biUnion (quadEdges (n:=n))

def triEdges {n:ℕ} (t:Tri n) : Finset (Finset (Fin n)) :=
  {{t.1,t.2.1},{t.2.1,t.2.2},{t.2.2,t.1}}

def dirEdges {n:ℕ} (t:Tri n) : Finset (Fin n×Fin n) :=
  {(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)}

def allEdges {n m:ℕ} (T:Fin m→Tri n) : Finset (Finset (Fin n)) :=
  Finset.univ.biUnion (fun i=>triEdges (T i))

abbrev LinkCycle {n m:ℕ} (T:Fin m→Tri n) (v:Fin n) (l:List (Fin n)) : Prop :=
  3≤l.length ∧ l.Nodup ∧ v∉l ∧ ∀ a b:Fin n,
    (∃ i:Fin m,vertices (T i)={v,a,b}) ↔
      (a,b)∈l.zip (l.drop 1++l.take 1) ∨ (b,a)∈l.zip (l.drop 1++l.take 1)

abbrev EdgePath {n m:ℕ} (T:Fin m→Tri n) (a b:Fin n) (l:List (Fin n)) : Prop :=
  l.head?=some a ∧ l.getLast?=some b ∧ ∀ p:Fin n×Fin n,
    p∈l.zip (l.drop 1)→{p.1,p.2}∈allEdges T

abbrev OrientClosed {n m:ℕ} (T:Fin m→Tri n) : Prop :=
  ∀ a b:Fin n, {a,b}∈allEdges T→a≠b∧
    (Finset.univ.filter (fun i:Fin m=>(a,b)∈dirEdges (T i))).card=1∧
    (Finset.univ.filter (fun i:Fin m=>(b,a)∈dirEdges (T i))).card=1

-- The finite data describing a closed connected orientable triangular
-- surface of Euler characteristic zero (all triangles are oriented).
structure TorusCombinatorics {n m:ℕ} (T:Fin m→Tri n) : Prop where
  positive : 0<n
  triangle_size : ∀ i,(vertices (T i)).card=3
  distinct : Function.Injective (fun i=>vertices (T i))
  used : ∀ v:Fin n,∃ i:Fin m,v∈vertices (T i)
  link : ∀ v:Fin n,∃ l:List (Fin n),LinkCycle T v l
  orientation : OrientClosed T
  connected : ∃ a:Fin n,∀ b:Fin n,∃ l:List (Fin n),EdgePath T a b l
  euler : n+m=(allEdges T).card

-- The sole non-formalized topology input: the classical classification
-- of closed connected orientable finite triangulated surfaces, with the
-- usual combinatorial vertex-link, orientation and Euler tests.
def SurfaceClassification : Prop :=
  ∀ (n m:ℕ) (T:Fin m→Tri n), TorusCombinatorics T →
    Nonempty (Realization T ≃ₜ (UnitAddCircle×UnitAddCircle))

end Szilassi
