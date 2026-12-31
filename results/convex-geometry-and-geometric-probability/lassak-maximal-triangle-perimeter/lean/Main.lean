import Body
import EuclidAll

noncomputable section
open scoped BigOperators
namespace Lassak

/-- Literal maximum-area statement in an arbitrary rank-two normed
space, using ordinary coordinate simplex volume; invariance under all
linear coordinate changes is proved in Coordinate. -/
theorem lassak_original {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    [FiniteDimensional ℝ E](hdim:Module.finrank ℝ E=2)(v:Ix 2→E)
    (hv:∀ i,‖v i‖≤1)
    (hm:∀ w:Ix 2→E,(∀ i,‖w i‖≤1)→simplexVolume (coords hdim ∘ w)≤simplexVolume (coords hdim ∘ v)):
    3*Real.sqrt 3≤normPerimeter v:=
  arbitrary_normed_plane hdim v ((maximal_ordinary_volume _ _).mpr ⟨hv,hm⟩)

/-- Exact equality characterization in the planar norm/gauge model:
all side lengths √3, and the normalized edge simplex is also maximal. -/
theorem lassak_planar_equality {G:Gauge 2}{v:Vertices 2}(hv:Maximal G v):
    perimeter G v=3*Real.sqrt 3 ↔
      (∀ i,ell G v i=Real.sqrt 3)∧Maximal G (normEdges G v):=by
  simpa only [planar_bound_value,planar_edge_value] using cycle_equality (by norm_num:0<2) hv

def normNormalizedEdges {n:ℕ}{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](v:Ix n→E):Ix n→E:=
  fun i=>(‖v i-v (prev i)‖)⁻¹ • (v i-v (prev i))

lemma norm_edges_coords {n:ℕ}{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (L:E ≃ₗ[ℝ] Vec n)(v:Ix n→E):
    L ∘ normNormalizedEdges v=normEdges (normGauge L) (L ∘ v):=by
  funext i
  simp [normNormalizedEdges,normEdges,normGauge,ell,edge,Function.comp_def,map_sub,map_smul]

/-- Every cyclic ordering, including its exact equality criterion, in
the actual arbitrary-dimensional normed space. -/
theorem actual_cycle_equality {n:ℕ}{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (L:E ≃ₗ[ℝ] Vec n)(hn:0<n)(v:Ix n→E)(hv:MaximalInNorm L v)(σ:Equiv.Perm (Ix n)):
    normPerimeter (v ∘ σ)=cycleBound n ↔
      (∀ i,‖v (σ i)-v (σ (prev i))‖=edgeBound n)∧
        MaximalInNorm L (normNormalizedEdges (v ∘ σ)):=by
  rw [←norm_perimeter_coords L, maximal_norm_iff L, norm_edges_coords L]
  have H:=hamiltonian_equality hn ((maximal_norm_iff L v).mp hv) σ
  simpa [ell,edge,normGauge,Function.comp_def] using H

/-- Exact ordinary coordinate-volume sharp example in the actual
Euclidean unit disk, rather than a hypothetical homogeneous gauge. -/
theorem lassak_sharp_actual :
    ∃ v:Ix 2→EuclidPlane,
      (∀ i,‖v i‖≤1) ∧
      (∀ w:Ix 2→EuclidPlane,(∀ i,‖w i‖≤1)→simplexVolume (euclidCoords ∘ w)≤simplexVolume (euclidCoords ∘ v)) ∧
      normPerimeter v=3*Real.sqrt 3:=by
  obtain ⟨v,hv,he⟩:=actual_euclid_sharp
  obtain ⟨hball,hmax⟩:=(maximal_ordinary_volume euclidCoords v).mp hv
  exact ⟨v,hball,hmax,he⟩

#print axioms lassak_original
#print axioms lassak_planar_equality
#print axioms lassak_sharp_actual
#print axioms actual_cycle_equality
#print axioms arbitrary_normed_hamiltonian
#print axioms arbitrary_normed_total
#print axioms compact_convex_body_cycles
#print axioms every_euclid_maximum_equilateral
#print axioms norm_maximal_coordinates

end Lassak
