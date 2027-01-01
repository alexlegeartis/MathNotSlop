import Coordinates
import Reference
import Faces
open Set MeasureTheory
open scoped ENNReal
namespace Honey
noncomputable section
theorem fair_hexagonal_tiling (rank : RankInput) (fan : FanInput)
    (shoelace : ShoelaceInput) (cycle : CycleInput) {ε : ℝ} (hε : 0<ε) :
    ∃ (p : Assignment) (P : ℝ),
      GeometricTiling p ∧
      (∀ c, IsCompact (tile (polygon p c)) ∧ Convex ℝ (tile (polygon p c))) ∧
      (∀ c, (tile (polygon p c)).extremePoints ℝ=range (polygon p c)) ∧
      (∀ c i, tile (polygon p c) ∩ {v | edgeEval (polygon p c) i v=0}=OnEdge p c i) ∧
      (∀ c, volume (tile (polygon p c)) = ENNReal.ofReal (3*Real.sqrt 3/2)) ∧
      (∀ c, perimeter (polygon p c)=P) ∧
      (∀ c d, c≠d → ¬Congruent (tile (polygon p c)) (tile (polygon p d))) ∧
      (∀ c i, len (polygon p c i-ref c i)<ε) := by
  obtain ⟨δ,hδ,fan'⟩ := fan
  have hη : 0<min ε δ := lt_min hε hδ
  obtain ⟨p,P,hclose,ha,hp,hsep⟩ := coordinates_exist rank hη
  obtain ⟨g,K,hK,hg,hv,him,he,hs⟩ := fan' p (fun v => (hclose v).trans_le (min_le_right _ _))
  have geo := realize reference_input g K hK hg hv him he hs
  refine ⟨p,P,geo,fun c => ⟨tile_compact _,tile_convex _⟩,
    fun c => actual_vertices (geo.shape c).1,fun c i => actual_edge (geo.shape c).1 i,?_,hp,?_,?_⟩
  · intro c
    rw [shoelace _ (geo.shape c).1,ha,abs_of_pos (by linarith [s_pos] : 0<3*s),s]; congr 1; ring
  · intro c d hcd h
    obtain ⟨σ,hσ,E⟩ := cycle _ _ (geo.shape c).1 (geo.shape d).1 h
    obtain ⟨j,hj⟩ := hsep c d hcd σ hσ
    exact hj (E j)
  · intro c i
    exact (hclose (vertex c i)).trans_le (min_le_left _ _)
end
end Honey
#print axioms Honey.fair_hexagonal_tiling
#print axioms Honey.coordinates_exist
#print axioms Honey.constraint_all_area
#print axioms Honey.moveVertex_inj
#print axioms Honey.realize
#print axioms Honey.reference_input
#print axioms Honey.actual_vertices
#print axioms Honey.actual_edge
#print axioms Honey.regular_side
#print axioms Honey.regular_angle
