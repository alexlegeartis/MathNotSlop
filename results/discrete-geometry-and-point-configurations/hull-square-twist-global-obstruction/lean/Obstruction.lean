import NearWitness

namespace SquareTwist

lemma reverse_six_tacos (F : NecessaryFold) (i : Fin 6) :
  F.above (inc i).third (inc i).u=F.above (inc i).third (inc i).v := by
  rw [F.antisymm (inc i).third (inc i).u (inc_adj i).2.1 (triple_pair_ut (actual_triple_overlap F i)).symm,
      F.antisymm (inc i).third (inc i).v (inc_adj i).2.2 (triple_pair_vt (actual_triple_overlap F i)).symm,
      exact_six_tacos F i]

/-- The six checked constraints force exactly the opposite final orientation
comparison to that enforced by the two M labels. No comparison between
nonoverlapping faces is used. -/
theorem six_constraints_chain (F : NecessaryFold) : F.above B A=F.above C D := by
  have h1 : F.above B A=F.above R A := exact_six_tacos F 0
  have h2 : F.above R A=F.above R B := reverse_six_tacos F 1
  have h3 : F.above R B=F.above D B := exact_six_tacos F 2
  have h4 : F.above D B=F.above D R := reverse_six_tacos F 3
  have h5 : F.above D R=F.above C R := exact_six_tacos F 4
  have h6 : F.above C R=F.above C D := reverse_six_tacos F 5
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))

lemma actual_overlap_AB (F : NecessaryFold) : Overlap F.maps A B := triple_pair_uv (actual_triple_overlap F 1)
lemma actual_overlap_DC (F : NecessaryFold) : Overlap F.maps D C := triple_pair_uv (actual_triple_overlap F 4)

/-- Exact Eq.(1): the two identical mountain labels, together with the equal
orientation of the two reflected pleats, force equal pairwise comparisons. -/
theorem same_mountain_order (F : NecessaryFold) : F.above B A=F.above D C := by
  have hB := F.mv eAB B A adjAB.symm (actual_overlap_AB F).symm
  have hD := F.mv eDC D C adjDC (actual_overlap_DC F)
  rw [mountainAB] at hB
  rw [mountainDC,←same_pleat_orientation F] at hD
  have hiff := hB.trans hD.symm
  cases hb : F.above B A <;> cases hd : F.above D C <;> simp_all

/-- No possible folded state even satisfies the subset of necessary facewise
conditions. Therefore in particular no full noncrossing flat fold exists. -/
theorem no_necessary_fold : ¬Nonempty NecessaryFold := by
  rintro ⟨F⟩
  have he : F.above D C = F.above C D := (same_mountain_order F).symm.trans (six_constraints_chain F)
  have ha := F.antisymm D C (by decide) (actual_overlap_DC F)
  rw [he] at ha
  cases h : F.above C D <;> simp [h] at ha

theorem no_global_flat_fold : ¬Nonempty GlobalFacewiseFold := by
  rintro ⟨F⟩; exact no_necessary_fold ⟨F.toNecessaryFold⟩

/-- Every actual boundary endpoint carries only one incident crease; arbitrary
M/V at such a straight boundary endpoint is locally unobstructed. -/
def incidentCount (v : ZP) : ℕ := (Finset.univ.filter (incident v)).card
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem boundary_vertex_single : ∀ v ∈ endpoints, ¬InteriorZ v → incidentCount v=1 := by decide

/-- The original counterexample at precisely the displayed alternating
2×2 pattern. Every interior vertex has a valid local angular fold, while no
noncrossing global facewise fold exists, even allowing arbitrary initial
orientations and arbitrary layer orders on the actual overlapping pairs. -/
theorem hull_counterexample :
    (∀ v ∈ endpoints, InteriorZ v → ∃ p i : Fin 4, v=diamondVertex p i ∧
      Nonempty (AngularState (angleGap p i) (fun r => (crease (rayEdge p i r)).full.mv))) ∧
    (∀ v ∈ endpoints, ¬InteriorZ v → incidentCount v=1) ∧ ¬Nonempty GlobalFacewiseFold :=
  ⟨every_interior_vertex_local,boundary_vertex_single,no_global_flat_fold⟩

end SquareTwist
