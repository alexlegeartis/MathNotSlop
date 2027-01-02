import Orbit
namespace Pouzet
open Finset Equiv
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
local instance : Fintype (Perm (Fin 4)) := fintypePerm
def row (s : Finset (Fin 4)) : Prop := ∀ t : Finset (Fin 4), raw2 s ⊆ raw2 t ↔ ∃ g : Perm (Fin 4), keeps g ∧ s.map g.toEmbedding ⊆ t
instance (s : Finset (Fin 4)) : Decidable (row s) := by unfold row; infer_instance
lemma row0 : row ∅ := by decide +kernel
lemma row1 : row {0} := by decide +kernel
lemma row2 : row {1} := by decide +kernel
lemma row3 : row {0,1} := by decide +kernel
lemma row4 : row {2} := by decide +kernel
lemma row5 : row {0,2} := by decide +kernel
lemma row6 : row {1,2} := by decide +kernel
lemma row7 : row {0,1,2} := by decide +kernel
lemma row8 : row {3} := by decide +kernel
lemma row9 : row {0,3} := by decide +kernel
lemma row10 : row {1,3} := by decide +kernel
lemma row11 : row {0,1,3} := by decide +kernel
lemma row12 : row {2,3} := by decide +kernel
lemma row13 : row {0,2,3} := by decide +kernel
lemma row14 : row {1,2,3} := by decide +kernel
lemma row15 : row {0,1,2,3} := by decide +kernel
lemma rows_all (s : Finset (Fin 4)) : s ∈ ({∅,{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}:Finset (Finset (Fin 4))) := by
  have h : ∀ s : Finset (Fin 4), s ∈ ({∅,{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}:Finset (Finset (Fin 4))) := by decide +kernel
  exact h s
lemma cert2 : SmallCert raw2 := by
  refine ⟨?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro s t
    have H := rows_all s
    simp only [mem_insert,mem_singleton] at H
    rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact row0 t
    · exact row1 t
    · exact row2 t
    · exact row3 t
    · exact row4 t
    · exact row5 t
    · exact row6 t
    · exact row7 t
    · exact row8 t
    · exact row9 t
    · exact row10 t
    · exact row11 t
    · exact row12 t
    · exact row13 t
    · exact row14 t
    · exact row15 t
end Pouzet
