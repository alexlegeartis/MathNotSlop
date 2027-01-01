import ConvexGeometry
import Checks

open Finset Set Function Topology
open scoped BigOperators
noncomputable section
namespace Szilassi

variable {n:ℕ} (P:Fin n→Row) (bits:Fin n→Bool)

def triIndex (i:Fin n) (side:Bool) : Fin (2*n) :=
  if side then secondTri i else firstTri i

theorem triIndex_face_ne {i j:Fin n} (h:i≠j) (s t:Bool) :
    triIndex i s≠triIndex j t := by
  intro he
  have E := congrArg Fin.val he
  cases s <;> cases t <;> simp [triIndex,firstTri,secondTri] at E
  all_goals
    exact h (Fin.ext (by omega))

theorem triIndex_covers (k:Fin (2*n)) : ∃ i:Fin n,∃ side:Bool,k=triIndex i side := by
  let i:Fin n := ⟨k.val/2,by omega⟩
  by_cases h:k.val%2=0
  · exact ⟨i,false,Fin.ext (by simp [triIndex,firstTri,i]; omega)⟩
  · exact ⟨i,true,Fin.ext (by simp [triIndex,secondTri,i]; omega)⟩

def quadImage (i:Fin n) : Set Point :=
  ⋃ s:Bool,simplexImage P (vertices (splitFaces bits (triIndex i s)))

theorem quadImage_pair (i:Fin n) :
    quadImage P bits i =
      simplexImage P (vertices (splitFaces bits (firstTri i))) ∪
      simplexImage P (vertices (splitFaces bits (secondTri i))) := by
  ext z
  change (z∈⋃ s:Bool,simplexImage P (vertices (splitFaces bits (triIndex i s)))) ↔ _
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨s,h⟩
    cases s
    · exact Or.inl (by simpa [triIndex] using h)
    · exact Or.inr (by simpa [triIndex] using h)
  · rintro (h|h)
    · exact ⟨false,by simpa [triIndex] using h⟩
    · exact ⟨true,by simpa [triIndex] using h⟩

theorem quad_range :
    Set.range (baryMap P (splitFaces bits))=⋃ i:Fin n,quadImage P bits i := by
  rw [range_baryMap]
  ext z
  simp only [Set.mem_iUnion,quadImage]
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨i,s,rfl⟩ := triIndex_covers k
    exact ⟨i,s,h⟩
  · exact fun ⟨i,s,h⟩=>⟨triIndex i s,h⟩

theorem tri_in_face (hQ:QuadCombinatorics bits) (i:Fin n) (s:Bool) :
    vertices (splitFaces bits (triIndex i s))⊆face i := by
  obtain ⟨_,_,_,_,_,_,_,hsplit⟩:=hQ
  rw [←(hsplit i).1]
  cases s
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

theorem edge_subset_tri {t:Tri n} {e:Finset (Fin n)} (h:e∈triEdges t) :
    e⊆vertices t := by
  simp only [triEdges,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl <;> simp [vertices,Finset.insert_subset_iff,Finset.singleton_subset_iff]

theorem edge_in_quad (hQ:QuadCombinatorics bits) {i:Fin n} {e:Finset (Fin n)}
    (he:e∈quadEdges i) : simplexImage P e⊆quadImage P bits i := by
  obtain ⟨_,_,_,_,_,_,_,hsplit⟩ := hQ
  have E := (hsplit i).2.2.1
  have he' : e∈triEdges (splitFaces bits (firstTri i))∪triEdges (splitFaces bits (secondTri i)) := by
    rw [E]
    exact Finset.mem_insert_of_mem he
  rw [quadImage_pair]
  intro z hz
  rcases Finset.mem_union.mp he' with h|h
  · exact Or.inl (simplexImage_mono P (edge_subset_tri h) hz)
  · exact Or.inr (simplexImage_mono P (edge_subset_tri h) hz)

theorem vertex_in_quad (hQ:QuadCombinatorics bits) {i v:Fin n} (hv:v∈face i) :
    simplexImage P {v}⊆quadImage P bits i := by
  obtain ⟨_,_,_,_,_,_,_,hsplit⟩ := hQ
  rw [←(hsplit i).1] at hv
  rw [quadImage_pair]
  intro z hz
  rcases Finset.mem_union.mp hv with h|h
  · exact Or.inl (simplexImage_mono P (Finset.singleton_subset_iff.mpr h) hz)
  · exact Or.inr (simplexImage_mono P (Finset.singleton_subset_iff.mpr h) hz)

theorem common_quad_subset (hQ:QuadCombinatorics bits) {i j:Fin n} (h:i≠j) :
    simplexImage P (face i∩face j)⊆quadImage P bits i := by
  have ⟨_,_,_,_,_,_,hov,_⟩ := hQ
  obtain ⟨hcard,hedge⟩ := hov i j h
  by_cases h2:(face i∩face j).card=2
  · exact edge_in_quad P bits hQ (hedge h2).1
  · have H:(face i∩face j).card=0∨(face i∩face j).card=1 := by omega
    rcases H with H|H
    · rw [Finset.card_eq_zero.mp H]
      intro z hz
      rw [quadImage_pair]
      exact Or.inl (simplexImage_mono P (Finset.empty_subset _) hz)
    · obtain ⟨v,hv⟩ := Finset.card_eq_one.mp H
      have hvi : v∈face i := by
        have hmem : v∈face i∩face j := by rw [hv]; simp
        exact (Finset.mem_inter.mp hmem).1
      rw [hv]
      exact vertex_in_quad P bits hQ hvi

theorem quad_intersection (hQ:QuadCombinatorics bits)
    (hP:∀ v,0<P v 3)
    (hs:∀ a b:Fin (2*n),a≠b→∃ c:Row,
      Separates P (vertices (splitFaces bits a)) (vertices (splitFaces bits b)) c)
    {i j:Fin n} (h:i≠j) :
    quadImage P bits i∩quadImage P bits j=simplexImage P (face i∩face j) := by
  apply Set.Subset.antisymm
  · rintro z ⟨hi,hj⟩
    obtain ⟨s,hsi⟩ := Set.mem_iUnion.mp hi
    obtain ⟨t,htj⟩ := Set.mem_iUnion.mp hj
    obtain ⟨c,hc⟩ := hs _ _ (triIndex_face_ne h s t)
    have E := separated_intersection P hP hc
    have H : z∈simplexImage P (vertices (splitFaces bits (triIndex i s))∩
        vertices (splitFaces bits (triIndex j t))) := by rw [←E]; exact ⟨hsi,htj⟩
    apply simplexImage_mono P _ H
    intro v hv
    exact Finset.mem_inter.mpr ⟨tri_in_face bits hQ i s (Finset.mem_inter.mp hv).1,
      tri_in_face bits hQ j t (Finset.mem_inter.mp hv).2⟩
  · intro z hz
    refine ⟨common_quad_subset P bits hQ h hz,?_⟩
    exact common_quad_subset P bits hQ h.symm (by simpa [Finset.inter_comm] using hz)

theorem quad_diagonal_intersection (hQ:QuadCombinatorics bits)
    (hP:∀ v,0<P v 3)
    (hs:∀ a b:Fin (2*n),a≠b→∃ c:Row,
      Separates P (vertices (splitFaces bits a)) (vertices (splitFaces bits b)) c)
    (i:Fin n) :
    simplexImage P (vertices (splitFaces bits (firstTri i)))∩
      simplexImage P (vertices (splitFaces bits (secondTri i)))=
        simplexImage P (diagonal i (bits i)) := by
  have h:firstTri i≠secondTri i := by intro H; have E:=congrArg Fin.val H; simp [firstTri,secondTri] at E
  obtain ⟨c,hc⟩:=hs _ _ h
  rw [separated_intersection P hP hc]
  obtain ⟨_,_,_,_,_,_,_,hsplit⟩ := hQ
  rw [(hsplit i).2.1]

theorem quad_contained_in_plane (hQ:QuadCombinatorics bits)
    (hP:∀ v,0<P v 3) {i:Fin n} {c:Row} (hc:FacePlane P (face i) c) :
    quadImage P bits i⊆{z|affine c z=0} := by
  intro z hz
  obtain ⟨s,h⟩ := Set.mem_iUnion.mp hz
  exact simplex_in_plane P hP hc (tri_in_face bits hQ i s) h

theorem face_triple_independent (hP:∀ v,0<P v 3)
    (fiso:∀ i:Fin n,∀ k j:Fin 4,k≠j→
      ∃ c:Row,Isolates P ((face i).erase (corners i k)) (corners i j) c)
    (i:Fin n) (k:Fin 4) :
    AffineIndependent ℝ (fun v:((face i).erase (corners i k))=>point (P v)) := by
  apply affineIndependent_of_isolators P hP
  intro v hv
  obtain ⟨hne,hf⟩:=Finset.mem_erase.mp hv
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
  exact fiso i k j (fun H=>hne (congrArg (corners i) H.symm))

theorem simplexImage_pair (a b:Fin n) :
    simplexImage P {a,b}=segment ℝ (point (P a)) (point (P b)) := by
  rw [simplexImage_eq_convexHull]
  rw [Finset.coe_insert,Finset.coe_singleton,Set.image_pair,convexHull_pair]

end Szilassi
