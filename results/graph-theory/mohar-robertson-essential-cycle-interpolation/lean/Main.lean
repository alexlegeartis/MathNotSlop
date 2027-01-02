import Final

namespace Interp
lemma chordParity (a b c d : ℕ) (ab : a < b) (cd : c < d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    (if a<c then (1:K) else 0) + (if a<d then 1 else 0) +
    (if b<c then 1 else 0) + (if b<d then 1 else 0) =
    if (a<c ∧ c<b ∧ b<d) ∨ (c<a ∧ a<d ∧ d<b) then 1 else 0 := by
  split_ifs <;> first | omega | decide
end Interp


namespace Interp
noncomputable section
open Finset
variable {V E ι : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E}
lemma no_circle [IsEmpty E] : IsEmpty (Circle G) := by
  constructor
  intro C
  obtain ⟨v,hv⟩ := C.nonempty
  have H := C.degree v
  have h : ((incident G v).filter (fun d => d.1 ∈ C.edges)) = ∅ := by
    ext d
    exact (isEmptyElim d.1)
  rw [h,Finset.card_empty,if_pos hv] at H
  omega
lemma edgeless_genus [IsEmpty E] (conn : Connected G) (R : Rotation G) : genusD R=0 := by
  haveI : Nonempty V := conn.1
  have hv := Fintype.card_pos (α:=V)
  have he := Fintype.card_eq_zero (α:=E)
  unfold genusD
  omega
lemma edgeless_no_two [IsEmpty E] (R : Rotation G) : ¬ HasTwo R := by
  rintro ⟨A,C,_⟩
  letI : IsEmpty (Circle G) := no_circle
  exact isEmptyElim A
theorem edgeless_family [IsEmpty E] (conn : Connected G)
    (C : ι→Circle G) (h : ∃ R : Rotation G,NonsepFamily C R) :
    ∃ l u : ℕ, (∃ R : Rotation G,genusD R=u) ∧ (∀ R : Rotation G,genusD R≤u) ∧
       ∀ k : ℕ, (∃ R : Rotation G,NonsepFamily C R∧genusD R=k) ↔ l≤k ∧ k≤u := by
  obtain ⟨R,hR⟩ := h
  refine ⟨0,0,⟨R,edgeless_genus conn R⟩,fun S=>le_of_eq (edgeless_genus conn S),?_⟩
  intro k
  constructor
  · rintro ⟨S,_,rfl⟩
    rw [edgeless_genus conn S]; exact ⟨le_rfl,le_rfl⟩
  · intro h
    exact ⟨R,hR,(edgeless_genus conn R).trans (show (0:ℕ)=k by omega)⟩
end
end Interp

#print Interp.Graph
#print Interp.Circle
#print Interp.Rotation
#print Interp.B
#print Interp.faceArc
#print Interp.sideArc
#print Interp.genusD
#print Interp.essentialD
#print Interp.HomologyData
#print Interp.GeometryInput
#print Interp.HasTwo
#print Interp.NonsepFamily
#check Interp.original_interpolation
#check Interp.essential_interval
#check Interp.fixed_family_interval
#check Interp.family_upper
#check Interp.two_upper
#check Interp.HomologyData.replace_pair
#check Interp.connect_good
#check Interp.good_upper
#check Interp.activate_all
#check Interp.rank_step
#check Interp.activation
#check Interp.cut_disjoint
#check Interp.chordParity
#print axioms Interp.original_interpolation
#print axioms Interp.essential_interval
#print axioms Interp.fixed_family_interval
#print axioms Interp.family_upper
#print axioms Interp.two_upper
#print axioms Interp.HomologyData.replace_pair
#print axioms Interp.HomologyData.rank_eq
#print axioms Interp.HomologyData.row_zero
#print axioms Interp.connect_good
#print axioms Interp.connect_layout
#print axioms Interp.match_mark
#print axioms Interp.good_upper
#print axioms Interp.activate_all
#print axioms Interp.activate_one
#print axioms Interp.pivot
#print axioms Interp.cut_disjoint
#print axioms Interp.chordParity
#print axioms Interp.B_alt
#print axioms Interp.local_swap
#print axioms Interp.local_shift
#print axioms Interp.row_difference
#print axioms Interp.direct_flip_form
#print axioms Interp.flip_path
#print axioms Interp.schedule
#print axioms Interp.rank_step
#print axioms Interp.activation
#print axioms Interp.circleMarks
#print axioms Interp.normalization
#print axioms Interp.path_rank_interval
#print axioms Interp.twoCircles
#print axioms Interp.edgeless_no_two
#print axioms Interp.edgeless_family
