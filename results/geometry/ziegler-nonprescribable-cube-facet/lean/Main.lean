import Relative

namespace CubeFacet

def GeometricSimple {m : ℕ} (A : Fin m→V) (b : Fin m→ℝ) : Prop :=
  ∀ x : V, Vertex A b x → Nonempty (Fin 4 ≃ {G : Set V // Facet A b G ∧ x∈G})

lemma P_geometric_simple : GeometricSimple A₀ b₀ := by
  intro x hx
  obtain ⟨e,_⟩ := actual_simple P_interior P_facets P_simple hx
  exact ⟨e⟩

-- Ziegler, Lectures on Polytopes, Problem 6.19(ii), 1995.
-- An actual full-dimensional simple four-polytope with a distinguished
-- facet combinatorially a cube, never projectively a standard cube
-- under ANY order isomorphism of its complete actual face lattice.
theorem ziegler_counterexample :
    ∃ (A : Fin 7→V) (b : Fin 7→ℝ) (F : FacePoset A b),
      Bounded A b ∧ (interior (Poly A b)).Nonempty ∧
      (∃ S : Finset V, Poly A b=convexHull ℝ (S : Set V)) ∧
      GeometricSimple A b ∧ Nonempty (Fin 7 ≃ {G : Set V // Facet A b G}) ∧
      Facet A b F.val ∧
      Nonempty ({G : Set V // RelFaces F.val G} ≃o {G : Set V3 // StdFaces G}) ∧
      ∀ (m : ℕ) (C : Fin m→V) (d : Fin m→ℝ), Bounded C d →
        (interior (Poly C d)).Nonempty →
        ∀ E : FacePoset A b≃o FacePoset C d, ¬ ProjectiveCube (E F).val := by
  classical
  refine ⟨A₀,b₀,markedFace,P_bounded,full_interior P_interior,?_,
    P_geometric_simple,⟨facetIndexEquiv P_interior P_facets⟩,face_is_facet P_interior P_facets 0,⟨relative_cube_lattice⟩,?_⟩
  · let S := (vertices_finite A₀ b₀).toFinset
    refine ⟨S,?_⟩
    rw [Set.Finite.coe_toFinset,poly_eq_hull_vertices P_bounded]
  · intro m C d hb hI E
    exact arbitrary_realization C d hb hI E

#print axioms ziegler_counterexample
#print axioms arbitrary_realization
#print axioms arbitrary_irredundant
#print axioms realization_obstruction
#print axioms marked_obstruction
#print axioms P_simple
#print axioms P_cube
#print axioms relative_cube_lattice
#print axioms relative_face_lift
#print axioms poly_eq_hull_vertices
#print axioms faces_injective
#print axioms facets_exact
#print axioms irredundant_representation
#print axioms transport_incidence

end CubeFacet
