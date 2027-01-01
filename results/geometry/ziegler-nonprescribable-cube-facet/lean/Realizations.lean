import Transport
namespace CubeFacet
noncomputable section

def markedFace : FacePoset A₀ b₀ :=
  ⟨FaceAt A₀ b₀ 0,Or.inr (face_exposed _ _ _)⟩

def vertexPolyEquiv {m n : ℕ} {A : Fin m→V} {b : Fin m→ℝ} {C : Fin n→V} {d : Fin n→ℝ}
    (h : Poly A b=Poly C d) : ActualVert A b≃ActualVert C d := by
  have he (x : V) : Vertex A b x↔Vertex C d x := by unfold Vertex; rw [h]
  exact {toFun:=fun x=>⟨x.val,(he _).mp x.property⟩
         invFun:=fun x=>⟨x.val,(he _).mpr x.property⟩
         left_inv:=fun _=>rfl
         right_inv:=fun _=>rfl}

theorem arbitrary_irredundant {n : ℕ} (C : Fin n→V) (d : Fin n→ℝ)
    (hb : Bounded C d) (hI : StrictInterior C d) (hW : FacetWitness C d)
    (E : FacePoset A₀ b₀≃o FacePoset C d) :
    ¬ ProjectiveCube (E markedFace).val := by
  let f := facetEquiv E
  let φ : Fin 7≃Fin n :=
    ((facetIndexEquiv P_interior P_facets).trans f).trans (facetIndexEquiv hI hW).symm
  let A : Fin 7→V := C ∘ φ
  let b : Fin 7→ℝ := d ∘ φ
  have hP : Poly A b=Poly C d := by
    ext x; constructor
    · intro hx i
      have hh := hx (φ.symm i)
      simpa [A,b] using hh
    · intro hx i
      exact hx (φ i)
  have he (i : Fin 7) : FaceAt A b i=FaceAt C d (φ i) := by
    unfold FaceAt; rw [hP]; rfl
  have hEq (i : Fin 7) :
      FaceAt C d (φ i)=(f (facetIndexEquiv P_interior P_facets i)).val := by
    let F := f (facetIndexEquiv P_interior P_facets i)
    have H := (facetIndexEquiv hI hW).apply_symm_apply F
    exact congrArg Subtype.val H
  have h0 : FaceAt A b 0=(E markedFace).val := by
    rw [he,hEq]
    exact congrArg Subtype.val
      (facetEquiv_face E (facetIndexEquiv P_interior P_facets 0))
  rw [← h0]
  apply realization_obstruction A b
  let e : VertSet A₀ b₀ ≃ VertSet A b :=
    (vertEquiv P_bounded hb E).trans (vertexPolyEquiv hP.symm)
  refine ⟨e,?_⟩
  intro x i
  rw [mem_active,mem_active]
  have hInc1 : Eval (A₀ i) x.val=b₀ i ↔ x.val∈FaceAt A₀ b₀ i :=
    ⟨fun h=>⟨x.property.1,h⟩,fun h=>h.2⟩
  have hInc2 : Eval (A i) (e x).val=b i ↔ (e x).val∈FaceAt A b i :=
    ⟨fun h=>⟨(e x).property.1,h⟩,fun h=>h.2⟩
  rw [hInc1,hInc2,he,hEq]
  exact transport_incidence P_bounded hb E x (facetIndexEquiv P_interior P_facets i)

-- Every realization, even presented by an arbitrary finite redundant
-- halfspace description, with an order-isomorphism of its actual face
-- lattice carrying the marked face, has a non-projectively-cubical facet.
theorem arbitrary_realization {m : ℕ} (A : Fin m→V) (b : Fin m→ℝ)
    (hb : Bounded A b) (hI : (interior (Poly A b)).Nonempty)
    (E : FacePoset A₀ b₀ ≃o FacePoset A b) :
    ¬ ProjectiveCube (E markedFace).val := by
  obtain ⟨n,C,d,hP,hC,hW⟩ := irredundant_representation A b hI
  have hB : Bounded C d := by unfold Bounded at *; rwa [hP]
  exact arbitrary_irredundant C d hB hC hW (E.trans (facePolyIso hP.symm))

end
end CubeFacet
