import QuadGeometry
import Body

open Finset Set Function Topology
open scoped BigOperators
noncomputable section
namespace Szilassi

variable {n:ℕ} (P:Fin n→Row) (bits:Fin n→Bool)

theorem subface_intersection {m:ℕ} (T:Fin m→Tri n)
    (hinj:Injective (baryMap P T)) {A B:Finset (Fin n)}
    (hA:∃ i:Fin m,A⊆vertices (T i)) (hB:∃ j:Fin m,B⊆vertices (T j)) :
    simplexImage P A∩simplexImage P B=simplexImage P (A∩B) := by
  obtain ⟨i,hi⟩:=hA
  obtain ⟨j,hj⟩:=hB
  ext z
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,⟨y,hy,he⟩⟩
    let x':Realization T:=⟨x,⟨i,simplex_mono hi hx⟩⟩
    let y':Realization T:=⟨y,⟨j,simplex_mono hj hy⟩⟩
    have H:x'=y':=hinj he.symm
    have E:x=y:=congrArg Subtype.val H
    refine ⟨x,⟨hx.1,hx.2.1,?_⟩,rfl⟩
    intro v hv
    by_cases h:v∈A
    · have hB':v∉B:=fun H=>hv (Finset.mem_inter.mpr ⟨h,H⟩)
      rw [E]
      exact hy.2.2 v hB'
    · exact hx.2.2 v h
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨w,simplex_mono Finset.inter_subset_left hw,rfl⟩,
      ⟨w,simplex_mono Finset.inter_subset_right hw,rfl⟩⟩

theorem quad_edge_subface (hQ:QuadCombinatorics bits) {e:Finset (Fin n)}
    (he:e∈allQuadEdges n) : ∃ k:Fin (2*n),e⊆vertices (splitFaces bits k) := by
  obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp he
  obtain ⟨_,_,_,_,_,_,_,hsplit⟩:=hQ
  have E := (hsplit i).2.2.1
  have hE : e∈triEdges (splitFaces bits (firstTri i))∪triEdges (splitFaces bits (secondTri i)) := by
    rw [E]
    exact Finset.mem_insert_of_mem hi
  rcases Finset.mem_union.mp hE with h|h
  · exact ⟨firstTri i,edge_subset_tri h⟩
  · exact ⟨secondTri i,edge_subset_tri h⟩

theorem corner_injective (hQ:QuadCombinatorics bits) (i:Fin n) : Injective (corners i) := by
  have hc:=hQ.1 i
  have H : (Finset.univ.image (corners i)).card=(Finset.univ:Finset (Fin 4)).card := by
    rw [←face,hc]
    simp
  have hI:=Finset.card_image_iff.mp H
  exact fun a b he=>hI (mem_univ a) (mem_univ b) he

theorem face_planes_distinct (hQ:QuadCombinatorics bits) (hP:∀ v,0<P v 3)
    (planes:Fin n→Row) (hp:∀ i,FacePlane P (face i) (planes i))
    {i j:Fin n} (h:i≠j) :
    {z:Point|affine (planes i) z=0}≠{z:Point|affine (planes j) z=0} := by
  have hn : ¬face j⊆face i := by
    intro H
    exact hQ.2.1 j i h.symm (Finset.eq_of_subset_of_card_le H (by rw [hQ.1 i,hQ.1 j]))
  obtain ⟨v,hj,hi⟩:=Finset.not_subset.mp hn
  have hz : affine (planes j) (point (P v))=0 :=
    affine_point_zero (hP v) (by simpa [hj] using (hp j).2 v)
  have hn' : affine (planes i) (point (P v))≠0 := by
    rw [affine_point (planes i) (P v) (hP v)]
    have Hd : dot (planes i) (P v)≠0 := by simpa [hi] using (hp i).2 v
    exact div_ne_zero (by exact_mod_cast Hd) (by exact_mod_cast (hP v).ne')
  intro E
  have H : point (P v)∈{z:Point|affine (planes j) z=0}:=hz
  rw [←E] at H
  exact hn' H

-- The conclusion spells out the actual geometry and combinatorics.
-- Each quadrilateral is the union of its two nondegenerate triangles
-- with precisely a common full diagonal, and every straight edge and
-- face intersection is exact.  No assertion about convexity of an
-- entire quadrilateral or congruence is needed.
structure EmbeddedQuadTorus (n:ℕ) (P:Fin n→Row) (bits:Fin n→Bool) : Prop where
  denominators : ∀ v,0<P v 3
  quads : QuadCombinatorics bits
  stars : ∀ v:Fin n,QuadStar v
  triangles : TorusCombinatorics (splitFaces bits)
  homeomorphism : Nonempty (Realization (splitFaces bits) ≃ₜ Torus)
  embedding : IsClosedEmbedding (baryMap P (splitFaces bits))
  vertex_distinct : Injective (fun v=>point (P v))
  corners_distinct : ∀ i:Fin n,Injective (corners i)
  triangle_independent : ∀ i:Fin (2*n),
    AffineIndependent ℝ (fun v:vertices (splitFaces bits i)=>point (P v))
  face_triples_independent : ∀ i:Fin n,∀ k:Fin 4,
    AffineIndependent ℝ (fun v:((face i).erase (corners i k))=>point (P v))
  planar_faces : ∃ planes:Fin n→Row,
    (∀ i,FacePlane P (face i) (planes i)∧quadImage P bits i⊆{z:Point|affine (planes i) z=0})∧
    (∀ i j,i≠j→{z:Point|affine (planes i) z=0}≠{z:Point|affine (planes j) z=0})
  simplices_are_convex_hulls : ∀ S:Finset (Fin n),
    simplexImage P S=convexHull ℝ ((fun i=>point (P i)) '' (S:Set (Fin n)))
  straight_edges : ∀ a b:Fin n,simplexImage P {a,b}=segment ℝ (point (P a)) (point (P b))
  triangle_intersections : ∀ i j:Fin (2*n),i≠j→
    simplexImage P (vertices (splitFaces bits i))∩simplexImage P (vertices (splitFaces bits j))=
      simplexImage P (vertices (splitFaces bits i)∩vertices (splitFaces bits j))
  edge_intersections : ∀ e f:Finset (Fin n),e∈allQuadEdges n→f∈allQuadEdges n→
    simplexImage P e∩simplexImage P f=simplexImage P (e∩f)
  quad_split : ∀ i:Fin n,quadImage P bits i =
    simplexImage P (vertices (splitFaces bits (firstTri i))) ∪
    simplexImage P (vertices (splitFaces bits (secondTri i)))
  quad_diagonal : ∀ i:Fin n,
    simplexImage P (vertices (splitFaces bits (firstTri i)))∩
    simplexImage P (vertices (splitFaces bits (secondTri i)))=
      simplexImage P (diagonal i (bits i))
  quad_intersections : ∀ i j:Fin n,i≠j→
    quadImage P bits i∩quadImage P bits j=simplexImage P (face i∩face j)
  actual_range : Set.range (baryMap P (splitFaces bits))=⋃ i:Fin n,quadImage P bits i

theorem certified_quad_torus (hclass:SurfaceClassification)
    (hQ:QuadCombinatorics bits) (hStar:∀ v:Fin n,QuadStar v)
    (hT:TorusCombinatorics (splitFaces bits))
    (hP:∀ v,0<P v 3)
    (hiso:∀ i:Fin (2*n),∀ v∈vertices (splitFaces bits i),∃ c:Row,
      Isolates P (vertices (splitFaces bits i)) v c)
    (hfiso:∀ i:Fin n,∀ k j:Fin 4,k≠j→∃ c:Row,
      Isolates P ((face i).erase (corners i k)) (corners i j) c)
    (hs:∀ i j:Fin (2*n),i≠j→∃ c:Row,
      Separates P (vertices (splitFaces bits i)) (vertices (splitFaces bits j)) c)
    (planes:Fin n→Row) (hp:∀ i,FacePlane P (face i) (planes i)) :
    EmbeddedQuadTorus n P bits := by
  obtain ⟨e⟩:=hclass n (2*n) (splitFaces bits) hT
  let _ : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
  let _ : CompactSpace (Realization (splitFaces bits)) := e.symm.compactSpace
  have hI := baryMap_injective P (splitFaces bits) hP hiso hs
  have hEmb := (continuous_baryMap P (splitFaces bits)).isClosedEmbedding hI
  refine {
    denominators := hP
    quads := hQ
    stars := hStar
    triangles := hT
    homeomorphism := ⟨e⟩
    embedding := hEmb
    vertex_distinct := point_injective_from_embedding P _ hT.used hI
    corners_distinct := corner_injective bits hQ
    triangle_independent := fun i=>affineIndependent_of_isolators P hP (hiso i)
    face_triples_independent := face_triple_independent P hP hfiso
    planar_faces := ⟨planes,fun i=>⟨hp i,quad_contained_in_plane P bits hQ hP (hp i)⟩,
      fun i j h=>face_planes_distinct P bits hQ hP planes hp h⟩
    simplices_are_convex_hulls := simplexImage_eq_convexHull P
    straight_edges := simplexImage_pair P
    triangle_intersections := ?_
    edge_intersections := ?_
    quad_split := quadImage_pair P bits
    quad_diagonal := quad_diagonal_intersection P bits hQ hP hs
    quad_intersections := fun i j h=>quad_intersection P bits hQ hP hs h
    actual_range := quad_range P bits
  }
  · intro i j h
    obtain ⟨c,hc⟩:=hs i j h
    exact separated_intersection P hP hc
  · intro e f he hf
    exact subface_intersection P _ hI (quad_edge_subface bits hQ he) (quad_edge_subface bits hQ hf)

end Szilassi
