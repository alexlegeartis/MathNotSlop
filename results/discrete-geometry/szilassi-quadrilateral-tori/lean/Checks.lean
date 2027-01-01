import Combinatorial

open Finset Set Function
namespace Szilassi

instance {n:ℕ} (P:Fin n→Row) (S:Finset (Fin n)) (c:Row) : Decidable (FacePlane P S c) := by
  unfold FacePlane; infer_instance
instance {n:ℕ} (P:Fin n→Row) (S:Finset (Fin n)) (v:Fin n) (c:Row) : Decidable (Isolates P S v c) := by
  unfold Isolates; infer_instance
instance {n:ℕ} (P:Fin n→Row) (A B:Finset (Fin n)) (c:Row) : Decidable (Separates P A B c) := by
  unfold Separates; infer_instance

abbrev QuadCombinatorics {n:ℕ} (bits:Fin n→Bool) : Prop :=
  (∀ i:Fin n,(face i).card=4)∧
  (∀ i j:Fin n,i≠j→face i≠face j)∧
  (allQuadEdges n).card=2*n∧
  (∀ v:Fin n,(Finset.univ.filter (fun i:Fin n=>v∈face i)).card=4)∧
  (∀ v:Fin n,((allQuadEdges n).filter (fun e=>v∈e)).card=4)∧
  (∀ a b:Fin n,(∃ j:Fin n,{a,b}∈quadEdges j)→
    (Finset.univ.filter (fun i:Fin n=>{a,b}∈quadEdges i)).card=2)∧
  (∀ i j:Fin n,i≠j→(face i∩face j).card≤2∧
    ((face i∩face j).card=2→face i∩face j∈quadEdges i∧face i∩face j∈quadEdges j))∧
  (∀ i:Fin n,
    vertices (splitFaces bits (firstTri i))∪vertices (splitFaces bits (secondTri i))=face i∧
    vertices (splitFaces bits (firstTri i))∩vertices (splitFaces bits (secondTri i))=diagonal i (bits i)∧
    (triEdges (splitFaces bits (firstTri i)))∪(triEdges (splitFaces bits (secondTri i)))=
      insert (diagonal i (bits i)) (quadEdges i)∧
    (triEdges (splitFaces bits (firstTri i)))∩(triEdges (splitFaces bits (secondTri i)))=
      {diagonal i (bits i)})

def starOrder {n:ℕ} (v:Fin n) : List (Fin n) :=
  [v,shift v (n-1),shift v (n-4),shift v (n-3)]

abbrev QuadStar {n:ℕ} (v:Fin n) : Prop :=
  (starOrder v).Nodup ∧ (starOrder v).length=4 ∧
  (∀ i:Fin n,i∈starOrder v↔v∈face i)∧
  (((Finset.univ.filter (fun i:Fin n=>v∈face i)).biUnion face).card=9)∧
  (∀ i j:Fin n,
    (i≠j∧∃ w:Fin n,w≠v∧{v,w}∈quadEdges i∧{v,w}∈quadEdges j)↔
      (i,j)∈(starOrder v).zip ((starOrder v).drop 1++(starOrder v).take 1)∨
      (j,i)∈(starOrder v).zip ((starOrder v).drop 1++(starOrder v).take 1))

end Szilassi
