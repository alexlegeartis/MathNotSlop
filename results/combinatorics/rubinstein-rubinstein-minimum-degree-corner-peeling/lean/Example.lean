import Core
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
namespace CornerPeeling
open Finset
open scoped symmDiff

abbrev Coord := Fin 8
abbrev Vertex := Concept Coord
abbrev Family := Class Coord
def a : Coord := 0
def b : Coord := 1
def P : Vertex := {2,3,4}
def Q : Vertex := {5,6,7}
def A : Family := P.powerset.image (insert a)
def B : Family := Q.powerset.image (insert b)
def C : Family := insert ∅ (A ∪ B)

lemma mem_A {v:Vertex} : v∈A ↔ ∃ U:Vertex, U⊆P ∧ insert a U=v := by
  simp [A,mem_image,mem_powerset]
lemma mem_B {v:Vertex} : v∈B ↔ ∃ U:Vertex, U⊆Q ∧ insert b U=v := by
  simp [B,mem_image,mem_powerset]
lemma mem_C {v:Vertex} : v∈C ↔ v=∅ ∨ v∈A ∨ v∈B := by
  simp [C]
lemma empty_in_C : (∅:Vertex)∈C := mem_C.mpr (Or.inl rfl)
lemma card_C : C.card=17 := by decide +kernel

/-- Decreasing sizes on each marked cube, then the connecting vertex. -/
def order : List Vertex :=
  [{0,2,3,4}, {0,2,3}, {0,2,4}, {0,3,4}, {0,2}, {0,3}, {0,4}, {0},
   {1,5,6,7}, {1,5,6}, {1,5,7}, {1,6,7}, {1,5}, {1,6}, {1,7}, {1}, ∅]

def satPeel (C:Family) : List Vertex → Bool
  | [] => decide (C=∅)
  | v::vs => decide (v∈C) && decide (CubeIn C v (dirs C v)) && satPeel (C.erase v) vs

lemma satPeel_correct {L:List Vertex} {D:Family} (h:satPeel D L=true) : Peeling Corner D L := by
  induction L generalizing D with
  | nil => simpa [satPeel,Peeling] using h
  | cons v L ih =>
    simp only [satPeel,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1,(corner_iff _ _).mpr h.1,ih h.2⟩

set_option maxHeartbeats 6000000 in
theorem order_valid : satPeel C order=true := by decide +kernel
theorem corner_peelable : CornerPeelable C := ⟨order,satPeel_correct order_valid⟩

lemma degree_empty : degree C ∅=2 := by decide +kernel
lemma dirs_empty : dirs C ∅={a,b} := by decide +kernel
lemma not_full_square : ({a,b}:Vertex)∉C := by decide +kernel
lemma empty_not_corner : ¬Corner C (∅:Vertex) := by
  intro h
  have ht := (corner_iff _ _).mp h
  rw [dirs_empty] at ht
  have H : ({a,b}:Vertex)∈cube ∅ {a,b} := mem_cube.mpr (by decide +kernel)
  exact not_full_square (ht.2 H)

set_option maxHeartbeats 6000000 in
lemma other_degree : ∀ v∈C, v≠∅ → 3≤degree C v := by decide +kernel

lemma min_forces_empty {v:Vertex} (h:MinVertex C v) : v=∅ := by
  by_contra hn
  have he:=h.2 ∅ empty_in_C
  rw [degree_empty] at he
  have hl:=other_degree v h.1 hn
  omega

theorem no_min_corner_peel : ¬MinCornerPeelable C := by
  apply no_joint_first (C:=C) ⟨∅,empty_in_C⟩
  intro v hv hm
  rw [min_forces_empty hm]
  exact empty_not_corner

end CornerPeeling
