import FaceIso
namespace CubeFacet
noncomputable section
variable {m n : ℕ} {A : Fin m→V} {b : Fin m→ℝ} {C : Fin n→V} {d : Fin n→ℝ}

lemma iso_bottom (e : FacePoset A b≃o FacePoset C d) :
    e (faceBottom A b)=faceBottom C d := by
  apply le_antisymm
  · have H := e.monotone (faceBottom_le (e.symm (faceBottom C d)))
    simpa using H
  · exact faceBottom_le _

lemma iso_top (e : FacePoset A b≃o FacePoset C d) :
    e (faceTop A b)=faceTop C d := by
  apply le_antisymm
  · exact le_faceTop _
  · have H := e.monotone (le_faceTop (e.symm (faceTop C d)))
    simpa using H

lemma map_ne_bottom (e : FacePoset A b≃o FacePoset C d) {F : FacePoset A b}
    (h : F≠faceBottom A b) : e F≠faceBottom C d := by
  rw [← iso_bottom e]
  exact fun H=>h (e.injective H)

lemma map_ne_top (e : FacePoset A b≃o FacePoset C d) {F : FacePoset A b}
    (h : F≠faceTop A b) : e F≠faceTop C d := by
  rw [← iso_top e]
  exact fun H=>h (e.injective H)

lemma atom_map (e : FacePoset A b≃o FacePoset C d) {F : FacePoset A b}
    (h : AtomFace F) : AtomFace (e F) := by
  refine ⟨map_ne_bottom e h.1,?_⟩
  intro G hG hne
  have H := e.symm.monotone hG
  have hg : e.symm G≤F := by simpa using H
  have hgne : e.symm G≠faceBottom A b := by
    have H := map_ne_bottom e.symm hne
    exact H
  have he := h.2 _ hg hgne
  simpa using congrArg e he

lemma coatom_map (e : FacePoset A b≃o FacePoset C d) {F : FacePoset A b}
    (h : CoatomFace F) : CoatomFace (e F) := by
  refine ⟨map_ne_bottom e h.1,map_ne_top e h.2.1,?_⟩
  intro G hG hne
  have H := e.symm.monotone hG
  have hg : F≤e.symm G := by simpa using H
  have hgne : e.symm G≠faceTop A b := map_ne_top e.symm hne
  have he := h.2.2 _ hg hgne
  simpa using congrArg e he

def atomEquiv (e : FacePoset A b≃o FacePoset C d) :
    {F : FacePoset A b // AtomFace F}≃{G : FacePoset C d // AtomFace G} :=
  {toFun:=fun F=>⟨e F.val,atom_map e F.property⟩
   invFun:=fun G=>⟨e.symm G.val,atom_map e.symm G.property⟩
   left_inv:=fun F=>Subtype.ext (e.symm_apply_apply F.val)
   right_inv:=fun G=>Subtype.ext (e.apply_symm_apply G.val)}

def coatomEquiv (e : FacePoset A b≃o FacePoset C d) :
    {F : FacePoset A b // CoatomFace F}≃{G : FacePoset C d // CoatomFace G} :=
  {toFun:=fun F=>⟨e F.val,coatom_map e F.property⟩
   invFun:=fun G=>⟨e.symm G.val,coatom_map e.symm G.property⟩
   left_inv:=fun F=>Subtype.ext (e.symm_apply_apply F.val)
   right_inv:=fun G=>Subtype.ext (e.apply_symm_apply G.val)}

abbrev ActualVert (A : Fin m→V) (b : Fin m→ℝ) := {x : V // Vertex A b x}
abbrev ActualFacet (A : Fin m→V) (b : Fin m→ℝ) := {F : Set V // Facet A b F}

def vertEquiv (hb : Bounded A b) (hd : Bounded C d) (e : FacePoset A b≃o FacePoset C d) :
    ActualVert A b≃ActualVert C d :=
  ((vertAtomEquiv hb).trans (atomEquiv e)).trans (vertAtomEquiv hd).symm

def facetEquiv (e : FacePoset A b≃o FacePoset C d) :
    ActualFacet A b≃ActualFacet C d :=
  ((facetCoatomEquiv A b).trans (coatomEquiv e)).trans (facetCoatomEquiv C d).symm

lemma vertEquiv_face (hb : Bounded A b) (hd : Bounded C d) (e : FacePoset A b≃o FacePoset C d)
    (x : ActualVert A b) : vertexFace (vertEquiv hb hd e x)=e (vertexFace x) := by
  let G := atomEquiv e (vertAtomEquiv hb x)
  have he := (vertAtomEquiv hd).apply_symm_apply G
  exact congrArg Subtype.val he

lemma facetEquiv_face (e : FacePoset A b≃o FacePoset C d) (F : ActualFacet A b) :
    facetFace (facetEquiv e F)=e (facetFace F) := rfl

lemma transport_incidence (hb : Bounded A b) (hd : Bounded C d) (e : FacePoset A b≃o FacePoset C d)
    (x : ActualVert A b) (F : ActualFacet A b) :
    x.val∈F.val ↔ (vertEquiv hb hd e x).val∈(facetEquiv e F).val := by
  rw [← incidence_atom_facet x F,← incidence_atom_facet (vertEquiv hb hd e x) (facetEquiv e F)]
  rw [vertEquiv_face,facetEquiv_face]
  exact e.le_iff_le.symm

def facePolyIso (h : Poly A b=Poly C d) : FacePoset A b≃o FacePoset C d := by
  have hF (F : Set V) : Facial A b F ↔ Facial C d F := by
    unfold Facial Exposed; rw [h]
  exact { toFun := fun F=>⟨F.val,(hF _).mp F.property⟩
          invFun := fun F=>⟨F.val,(hF _).mpr F.property⟩
          left_inv := fun _=>rfl
          right_inv := fun _=>rfl
          map_rel_iff' := Iff.rfl }

lemma facePolyIso_val (h : Poly A b=Poly C d) (F : FacePoset A b) :
    (facePolyIso h F).val=F.val := rfl

end
end CubeFacet
