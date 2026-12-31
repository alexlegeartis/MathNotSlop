import Triangles
import Mathlib.Data.Fin.VecNotation

namespace SquareTwist

abbrev Face := Fin 25

def faceQuad : Face → Quad := ![
  ![(0,5),(0,0),(1,0),(1,5)],
  ![(0,9),(0,5),(1,5),(5,9)],
  ![(0,11),(0,9),(5,9),(5,11)],
  ![(0,15),(0,11),(5,11),(1,15)],
  ![(0,20),(0,15),(1,15),(1,20)],
  ![(1,5),(1,0),(5,0),(5,1)],
  ![(1,5),(5,1),(9,5),(5,9)],
  ![(1,20),(1,15),(5,19),(5,20)],
  ![(1,15),(5,11),(9,15),(5,19)],
  ![(5,1),(5,0),(15,0),(15,1)],
  ![(9,5),(5,1),(15,1),(11,5)],
  ![(5,11),(5,9),(9,5),(9,15)],
  ![(5,20),(5,19),(15,19),(15,20)],
  ![(5,19),(9,15),(11,15),(15,19)],
  ![(9,15),(9,5),(11,5),(11,15)],
  ![(11,15),(11,5),(15,9),(15,11)],
  ![(11,5),(15,1),(19,5),(15,9)],
  ![(11,15),(15,11),(19,15),(15,19)],
  ![(15,1),(15,0),(19,0),(19,5)],
  ![(15,11),(15,9),(20,9),(20,11)],
  ![(15,9),(19,5),(20,5),(20,9)],
  ![(19,15),(15,11),(20,11),(20,15)],
  ![(15,20),(15,19),(19,15),(19,20)],
  ![(19,5),(19,0),(20,0),(20,5)],
  ![(19,20),(19,15),(20,15),(20,20)]]

instance instStrictQuadDec (q : Quad) : Decidable (StrictQuad q) :=
  inferInstanceAs (Decidable (∀ i : Fin 4,0<cz (q i) (q (i+1)) (q (i+2)) ∧ 0<cz (q i) (q (i+1)) (q (i+3))))

instance instSepDec (q r : Quad) : Decidable (Sep q r) :=
  inferInstanceAs (Decidable (∃ i : Fin 4,∀ j : Fin 4,cz (q i) (q (i+1)) (r j)≤0))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem face_strict (f : Face) : StrictQuad (faceQuad f) := by
  fin_cases f <;> decide

/- The arithmetic table proves each pair has an actual separating edge. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem face_sep (f g : Face) (hne : f≠g) : Sep (faceQuad f) (faceQuad g) ∨ Sep (faceQuad g) (faceQuad f) := by
  have hall (i : Face) : ∀ j : Face, i=j ∨ Sep (faceQuad i) (faceQuad j) ∨ Sep (faceQuad j) (faceQuad i) := by
    fin_cases i <;> decide
  exact (hall f g).resolve_left hne

lemma interior_disjoint {f g : Face} (hne : f≠g) {p : P} (hf : openQ (faceQuad f) p) (hg : openQ (faceQuad g) p) : False := by
  rcases face_sep f g hne with hs|hs
  · exact separated_disjoint (face_strict g) hs hf (open_closed hg)
  · exact separated_disjoint (face_strict f) hs hg (open_closed hf)

/-- All true face interiors are nonempty. -/
lemma face_nonempty (f : Face) : ∃ p,openQ (faceQuad f) p := ⟨_,center_open (face_strict f)⟩

end SquareTwist
