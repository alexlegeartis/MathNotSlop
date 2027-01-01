import Minimal
namespace CubeFacet
noncomputable section

def Facial {m : ℕ} (A : Fin m→V) (b : Fin m→ℝ) (F : Set V) : Prop :=
  F=∅ ∨ Exposed A b F

abbrev FacePoset {m : ℕ} (A : Fin m→V) (b : Fin m→ℝ) := {F : Set V // Facial A b F}

def faceBottom {m : ℕ} (A : Fin m→V) (b : Fin m→ℝ) : FacePoset A b :=
  ⟨∅,Or.inl rfl⟩

lemma exposed_top {m : ℕ} (A : Fin m→V) (b : Fin m→ℝ) : Exposed A b (Poly A b) := by
  refine ⟨0,0,fun x hx=>?_,?_⟩
  · rw [eval_symm,eval_zero]
  · ext x; simp [eval_symm 0 x,eval_zero]

def faceTop {m : ℕ} (A : Fin m→V) (b : Fin m→ℝ) : FacePoset A b :=
  ⟨Poly A b,Or.inr (exposed_top A b)⟩

lemma faceBottom_le {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ} (F : FacePoset A b) :
    faceBottom A b≤F := Set.empty_subset _
lemma le_faceTop {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ} (F : FacePoset A b) :
    F≤faceTop A b := by
  rcases F.property with h|h
  · change F.val⊆Poly A b; rw [h]; exact Set.empty_subset _
  · exact exposed_subset h

lemma bottom_iff_empty {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ} {F : FacePoset A b} :
    F=faceBottom A b ↔ F.val=∅ :=
  ⟨fun h=>congrArg Subtype.val h,fun h=>Subtype.ext h⟩
lemma top_iff_poly {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ} {F : FacePoset A b} :
    F=faceTop A b ↔ F.val=Poly A b :=
  ⟨fun h=>congrArg Subtype.val h,fun h=>Subtype.ext h⟩

def AtomFace {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ} (F : FacePoset A b) : Prop :=
  F≠faceBottom A b ∧ ∀ G : FacePoset A b, G≤F → G≠faceBottom A b → G=F

def CoatomFace {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ} (F : FacePoset A b) : Prop :=
  F≠faceBottom A b ∧ F≠faceTop A b ∧ ∀ G : FacePoset A b, F≤G → G≠faceTop A b → G=F

lemma vertex_exposed {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ} {x : V} (hx : Vertex A b x) :
    Exposed A b {x} := by
  have he : Cell A b (active A b x)={x} := by
    ext y;constructor
    · intro hy
      exact Set.mem_singleton_iff.mpr (vertex_eq_of_active_subset hx hy.2).symm
    · intro hy
      obtain rfl := Set.mem_singleton_iff.mp hy
      exact ⟨hx.1,fun _ h=>h⟩
  rw [← he]
  exact cell_exposed _ _ _

def vertexFace {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ} (x : {x : V // Vertex A b x}) :
    FacePoset A b := ⟨{x.val},Or.inr (vertex_exposed x.property)⟩

lemma vertex_atom {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ} (x : {x : V // Vertex A b x}) :
    AtomFace (vertexFace x) := by
  refine ⟨?_,?_⟩
  · intro h
    have he := bottom_iff_empty.mp h
    exact (Set.singleton_nonempty x.val).ne_empty he
  · intro G hG hne
    have hne' : G.val.Nonempty := Set.nonempty_iff_ne_empty.mpr
      (fun he=>hne (bottom_iff_empty.mpr he))
    obtain ⟨y,hy⟩ := hne'
    have hxy : y=x.val := Set.mem_singleton_iff.mp (hG hy)
    apply Subtype.ext
    apply Set.Subset.antisymm hG
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact hxy ▸ hy

lemma atom_vertex {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ} (hb : Bounded A b)
    {F : FacePoset A b} (h : AtomFace F) :
    ∃ x : {x : V // Vertex A b x}, vertexFace x=F := by
  have hne : F.val.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun he=>h.1 (bottom_iff_empty.mpr he))
  have hF : Exposed A b F.val := F.property.resolve_left (Set.nonempty_iff_ne_empty.mp hne)
  have he : {x : V | Vertex A b x ∧ x∈F.val}.Nonempty := by
    by_contra! h0
    have hz : {x : V | Vertex A b x ∧ x∈F.val}=∅ := h0
    have hh := exposed_hull hb hF
    rw [hz,convexHull_empty] at hh
    exact hne.ne_empty hh
  obtain ⟨x,hx,hxF⟩ := he
  let v : {x : V // Vertex A b x} := ⟨x,hx⟩
  refine ⟨v,h.2 (vertexFace v) ?_ (vertex_atom v).1⟩
  intro y hy
  obtain rfl := Set.mem_singleton_iff.mp hy
  exact hxF

def vertAtomEquiv {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ} (hb : Bounded A b) :
    {x : V // Vertex A b x} ≃ {F : FacePoset A b // AtomFace F} :=
  Equiv.ofBijective (fun x=>⟨vertexFace x,vertex_atom x⟩)
    ⟨fun x y h=>Subtype.ext (Set.singleton_eq_singleton_iff.mp
      (congrArg (fun F : {F : FacePoset A b // AtomFace F}=>F.val.val) h)),
     fun F=>by obtain ⟨x,hx⟩ := atom_vertex hb F.property; exact ⟨x,Subtype.ext hx⟩⟩

def facetFace {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ} (F : {F : Set V // Facet A b F}) :
    FacePoset A b := ⟨F.val,Or.inr F.property.1⟩

lemma facet_coatom {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ} (F : {F : Set V // Facet A b F}) :
    CoatomFace (facetFace F) := by
  refine ⟨fun he=>F.property.2.1.ne_empty (bottom_iff_empty.mp he),
    fun he=>F.property.2.2.1 (top_iff_poly.mp he),?_⟩
  intro G hG hne
  have hGne : G.val≠∅ := by
    obtain ⟨x,hx⟩ := F.property.2.1
    intro h
    have hh := hG hx
    rw [h] at hh
    exact hh
  have hE := G.property.resolve_left hGne
  exact Subtype.ext (F.property.2.2.2 G.val hE hG (fun he=>hne (top_iff_poly.mpr he)))

lemma coatom_facet {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ} {F : FacePoset A b}
    (h : CoatomFace F) : Facet A b F.val := by
  have hne : F.val≠∅ := fun he=>h.1 (bottom_iff_empty.mpr he)
  refine ⟨F.property.resolve_left hne,Set.nonempty_iff_ne_empty.mpr hne,
    fun he=>h.2.1 (top_iff_poly.mpr he),?_⟩
  intro G hG hsub hpr
  let g : FacePoset A b := ⟨G,Or.inr hG⟩
  exact congrArg Subtype.val (h.2.2 g hsub (fun he=>hpr (top_iff_poly.mp he)))

def facetCoatomEquiv {m : ℕ} (A : Fin m→V) (b : Fin m→ℝ) :
    {F : Set V // Facet A b F} ≃ {F : FacePoset A b // CoatomFace F} :=
  {toFun:=fun F=>⟨facetFace F,facet_coatom F⟩
   invFun:=fun G=>⟨G.val.val,coatom_facet G.property⟩
   left_inv:=fun _=>rfl
   right_inv:=fun _=>rfl}

def facetIndexEquiv {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ}
    (hI : StrictInterior A b) (hW : FacetWitness A b) :
    Fin m≃{F : Set V // Facet A b F} :=
  Equiv.ofBijective (fun i=>⟨FaceAt A b i,face_is_facet hI hW i⟩)
    ⟨fun i j he=>faces_injective hW (congrArg Subtype.val he),
     fun F=>by obtain ⟨i,hi⟩ := (facets_exact hI hW F.val).mp F.property
               exact ⟨i,Subtype.ext hi.symm⟩⟩

lemma incidence_atom_facet {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ}
    (x : {x : V // Vertex A b x}) (F : {F : Set V // Facet A b F}) :
    vertexFace x≤facetFace F ↔ x.val∈F.val := by
  constructor
  · intro h; exact h (Set.mem_singleton _)
  · intro h y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact h

end
end CubeFacet
