import SquareFaces
import LocalCheck10
import LocalCheck11
import SepCheck10
import SepCheck11
import QuadCheck10
import QuadCheck11
import TopologyCheck10
import TopologyCheck11

open Set Function Topology
namespace Szilassi

theorem ten_quad_torus (hclass:SurfaceClassification) :
    EmbeddedQuadTorus 10 rows10 bits10 :=
  certified_quad_torus rows10 bits10 hclass quads10 quadStars10 torus10 positive10
    (fun i v hv=>⟨iso10 i v,isolates10 i v hv⟩)
    (fun i k j h=>⟨faceIso10 i k j,faceIsolates10 i k j h⟩)
    (fun i j h=>⟨sep10 i j,separators10 i j h⟩) plane10 planes10

theorem eleven_quad_torus (hclass:SurfaceClassification) :
    EmbeddedQuadTorus 11 rows11 bits11 :=
  certified_quad_torus rows11 bits11 hclass quads11 quadStars11 torus11 positive11
    (fun i v hv=>⟨iso11 i v,isolates11 i v hv⟩)
    (fun i k j h=>⟨faceIso11 i k j,faceIsolates11 i k j h⟩)
    (fun i j h=>⟨sep11 i j,separators11 i j h⟩) plane11 planes11

-- Both exact original surface constructions (2008 scope; also the
-- surface part of 1986).
theorem main_surface (hclass:SurfaceClassification) :
    EmbeddedQuadTorus 10 rows10 bits10 ∧ EmbeddedQuadTorus 11 rows11 bits11 :=
  ⟨ten_quad_torus hclass,eleven_quad_torus hclass⟩

-- Each original quadrilateral is actually homeomorphic to a closed
-- square by the explicitly constructed two-affine-triangle map.
theorem main_face_disks (hclass:SurfaceClassification) :
    (∀ i:Fin 10,Nonempty (UnitSquare ≃ₜ quadImage rows10 bits10 i))∧
    (∀ i:Fin 11,Nonempty (UnitSquare ≃ₜ quadImage rows11 bits11 i)) :=
  ⟨quad_face_is_square (ten_quad_torus hclass),quad_face_is_square (eleven_quad_torus hclass)⟩

-- The stronger historical ordinary-polyhedron solid-side condition
-- follows from the separately sourced general separation theorem.
theorem main (hclass:SurfaceClassification) (hsep:TorusSeparation) :
    (EmbeddedQuadTorus 10 rows10 bits10 ∧
      (∀ i:Fin 10,Nonempty (UnitSquare ≃ₜ quadImage rows10 bits10 i))∧
      OrdinaryBody (Set.range (baryMap rows10 tris10))) ∧
    (EmbeddedQuadTorus 11 rows11 bits11 ∧
      (∀ i:Fin 11,Nonempty (UnitSquare ≃ₜ quadImage rows11 bits11 i))∧
      OrdinaryBody (Set.range (baryMap rows11 tris11))) := by
  obtain ⟨h10,h11⟩:=main_surface hclass
  exact ⟨⟨h10,quad_face_is_square h10,ordinary_body_of_separation rows10 tris10 hclass torus10 h10.embedding.injective hsep⟩,
    ⟨h11,quad_face_is_square h11,ordinary_body_of_separation rows11 tris11 hclass torus11 h11.embedding.injective hsep⟩⟩

#print axioms positive10
#print axioms positive11
#print axioms planes10
#print axioms planes11
#print axioms isolates10
#print axioms isolates11
#print axioms faceIsolates10
#print axioms faceIsolates11
#print axioms separators10
#print axioms separators11
#print axioms quads10
#print axioms quads11
#print axioms quadStars10
#print axioms quadStars11
#print axioms torus10
#print axioms torus11
#print axioms support_inter
#print axioms same_simplex_injective
#print axioms separated_intersection
#print axioms affineIndependent_of_isolators
#print axioms simplexImage_eq_convexHull
#print axioms baryMap_injective
#print axioms quad_intersection
#print axioms quad_diagonal_intersection
#print axioms quad_contained_in_plane
#print axioms face_triple_independent
#print axioms subface_intersection
#print axioms face_planes_distinct
#print axioms certified_quad_torus
#print axioms polygonal_connected
#print axioms ordinary_body_of_separation
#print axioms squareWeights_recover
#print axioms reconstruct_first
#print axioms reconstruct_second
#print axioms square_patch_homeomorphism
#print axioms quad_face_is_square
#print axioms main_face_disks
#print axioms main_surface
#print axioms main

end Szilassi
