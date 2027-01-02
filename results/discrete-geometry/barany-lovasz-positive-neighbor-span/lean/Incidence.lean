import Local
noncomputable section
namespace BL
/-- Boundary cycle of each local face, represented by its oriented consecutive pairs. -/
def localEdges : LocalF→List (LocalV × LocalV)
  | .va i => [(.v i,.v (i+1)),(.v (i+1),.a i),(.a i,.v i)]
  | .av i => [(.a i,.a (i+1)),(.a (i+1),.v (i+1)),(.v (i+1),.a i)]
  | .ab i => [(.a i,.a (i+1)),(.a (i+1),.b (i+1)),(.b (i+1),.b i),(.b i,.a i)]
  | .top => [(.b 0,.b 1),(.b 1,.b 2),(.b 2,.b 3),(.b 3,.b 0)]
def outerEdge (e : LocalV×LocalV) : Bool := match e with | (.v _,.v _) => true | _ => false
/-- All the local interior boundary edges are paired with another face,
with exactly the two endpoints in the intersection. -/
lemma local_mate (f : LocalF) : ∀ e∈localEdges f, outerEdge e=false →
    ∃ g : LocalF, g≠f ∧ localFace f∩localFace g = {e.1,e.2} := by
  cases f
  case va i => fin_cases i <;> decide
  case av i => fin_cases i <;> decide
  case ab i => fin_cases i <;> decide
  case top => decide
lemma local_edge_distinct (f : LocalF) : ∀ e∈localEdges f, e.1≠e.2 := by
  cases f
  case va i => fin_cases i <;> decide
  case av i => fin_cases i <;> decide
  case ab i => fin_cases i <;> decide
  case top => decide
lemma local_edge_vertices (f : LocalF) : ∀ e∈localEdges f, e.1∈localFace f ∧ e.2∈localFace f := by
  cases f
  case va i => fin_cases i <;> decide
  case av i => fin_cases i <;> decide
  case ab i => fin_cases i <;> decide
  case top => decide
lemma local_faces_inj : Function.Injective localFace := by
  intro f g h
  have K : ∀ f g : LocalF, localFace f=localFace g → f=g := by decide
  exact K f g h
lemma local_outer_edges (f : LocalF) (e : LocalV×LocalV) (he : e∈localEdges f) (ho : outerEdge e=true) :
    ∃ i : Fin 4, f=.va i ∧ e=(.v i,.v (i+1)) := by
  cases f
  case va i =>
    simp [localEdges] at he
    rcases he with h|h|h
    · exact ⟨i,rfl,h⟩
    · rw [h] at ho; contradiction
    · rw [h] at ho; contradiction
  case av i =>
    simp [localEdges] at he; rcases he with h|h|h <;> rw [h] at ho <;> contradiction
  case ab i =>
    simp [localEdges] at he; rcases he with h|h|h|h <;> rw [h] at ho <;> contradiction
  case top =>
    simp [localEdges] at he; rcases he with h|h|h|h <;> rw [h] at ho <;> contradiction
end BL
