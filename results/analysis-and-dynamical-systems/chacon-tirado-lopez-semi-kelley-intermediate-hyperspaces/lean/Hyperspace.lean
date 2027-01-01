import Continuum
namespace Spiral
open Set TopologicalSpace Filter
open scoped Topology
noncomputable section

/-- Canonical inclusion of a compact subset of a subspace into its ambient
space. No compactness of the ambient subspace is needed for this map. -/
def includeComp {Z : Type*} [TopologicalSpace Z] (S : Set Z)
    (A : NonemptyCompacts S) : NonemptyCompacts Z :=
  A.map Subtype.val continuous_subtype_val
theorem includeComp_embedding {Z : Type*} [TopologicalSpace Z] (S : Set Z) :
    Topology.IsEmbedding (includeComp S) :=
  Topology.IsEmbedding.subtypeVal.nonemptyCompacts_map

theorem includeComp_range {Z : Type*} [TopologicalSpace Z] [T2Space Z] (S : Set Z) :
    Set.range (includeComp S)={A : NonemptyCompacts Z | (A:Set Z)⊆S} := by
  ext A
  constructor
  · rintro ⟨B,rfl⟩
    rintro _ ⟨x,hx,rfl⟩
    exact x.property
  · intro h
    let Bset : Set S := Subtype.val ⁻¹' (A:Set Z)
    have hImage : Subtype.val '' Bset=(A:Set Z) := by
      apply image_preimage_eq_of_subset
      intro x hx
      exact ⟨⟨x,h hx⟩,rfl⟩
    have hC : IsCompact Bset := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,hImage]
      exact A.isCompact
    have hn : Bset.Nonempty := by
      obtain ⟨x,hx⟩ := A.nonempty
      exact ⟨⟨x,h hx⟩,hx⟩
    let B : NonemptyCompacts S := ⟨⟨Bset,hC⟩,hn⟩
    exact ⟨B,NonemptyCompacts.ext hImage⟩

theorem includeComp_le_iff {Z : Type*} [TopologicalSpace Z] (S : Set Z)
    (A B : NonemptyCompacts S) : includeComp S A ≤ includeComp S B ↔ A ≤ B := by
  constructor
  · intro h x hx
    obtain ⟨y,hy,he⟩ := h (show x.val∈includeComp S A from ⟨x,hx,rfl⟩)
    have h' : y=x := Subtype.ext he
    exact h' ▸ hy
  · intro h x hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨y,h hy,rfl⟩

theorem includeComp_connected_iff {Z : Type*} [TopologicalSpace Z] (S : Set Z)
    (A : NonemptyCompacts S) :
    IsConnected (includeComp S A : Set Z) ↔ IsConnected (A:Set S) := by
  have H := Topology.IsInducing.subtypeVal.isPreconnected_image (s:=(A:Set S))
  constructor
  · intro h
    exact ⟨A.nonempty,H.mp h.isPreconnected⟩
  · intro h
    exact h.image _ continuous_subtype_val.continuousOn

abbrev ConnectedCompacts (Z : Type*) [TopologicalSpace Z] :=
  {A : NonemptyCompacts Z // IsConnected (A:Set Z)}

def connectedImage {Z : Type*} [TopologicalSpace Z] (S : Set Z) :
    ConnectedCompacts S → NonemptyCompacts Z := fun A => includeComp S A.val

theorem connectedImage_embedding {Z : Type*} [TopologicalSpace Z] (S : Set Z) :
    Topology.IsEmbedding (connectedImage S) :=
  (includeComp_embedding S).comp Topology.IsEmbedding.subtypeVal

theorem connectedImage_range {Z : Type*} [TopologicalSpace Z] [T2Space Z] (S : Set Z) :
    range (connectedImage S)={A : NonemptyCompacts Z | IsConnected (A:Set Z) ∧ (A:Set Z)⊆S} := by
  ext A
  constructor
  · rintro ⟨B,rfl⟩
    refine ⟨(includeComp_connected_iff S B.val).mpr B.property,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact x.property
  · intro h
    have hr : A∈range (includeComp S) := by rw [includeComp_range]; exact h.2
    obtain ⟨B,rfl⟩ := hr
    exact ⟨⟨B,(includeComp_connected_iff S B).mp h.1⟩,rfl⟩

/-- The formal Cont(Y) is precisely the Vietoris hyperspace C(Y). -/
def contHomeo (Y : Set H) : ConnectedCompacts Y ≃ₜ Cont Y :=
  (connectedImage_embedding Y).toHomeomorph.trans (Homeomorph.setCongr (connectedImage_range Y))

theorem contHomeo_val (Y : Set H) (A : ConnectedCompacts Y) :
    (contHomeo Y A).val=includeComp Y A.val := rfl

theorem contHomeo_order (Y : Set H) (A B : ConnectedCompacts Y) :
    (contHomeo Y A).val ≤ (contHomeo Y B).val ↔ A.val ≤ B.val :=
  includeComp_le_iff _ _ _

instance : CompactSpace X := isCompact_iff_compactSpace.mp X_compact

/-- Exact full hyperspace 2^X: X compact Hausdorff, so its nonempty closed
sets are exactly its nonempty compact sets. -/
theorem X_closed_compact_iff (A : Set X) : IsClosed A↔IsCompact A :=
  ⟨IsClosed.isCompact,IsCompact.isClosed⟩

def fullHomeo : NonemptyCompacts X ≃ₜ Fullset :=
  (includeComp_embedding X).toHomeomorph.trans (Homeomorph.setCongr (includeComp_range X))

def connectedHomeo : ConnectedCompacts X ≃ₜ Cset :=
  (connectedImage_embedding X).toHomeomorph.trans (Homeomorph.setCongr (connectedImage_range X))

theorem fullHomeo_val (A : NonemptyCompacts X) : (fullHomeo A).val=includeComp X A := rfl
theorem connectedHomeo_val (A : ConnectedCompacts X) : (connectedHomeo A).val=includeComp X A.val := rfl

/-- Generic form of the source's maximality, with the inclusion relation
written explicitly to facilitate topological transport. -/
def RelDown {Z : Type*} (R : Z→Z→Prop) (U : Set Z) : Set Z :=
  {x | ∃ y∈U, R x y}
def RelMax {Z : Type*} [TopologicalSpace Z] (R : Z→Z→Prop) (M K : Z) : Prop :=
  R M K ∧ ∀ L : Z, R M L → ¬R L M → R L K →
    ∃ U : Set Z, IsOpen U ∧ L∈U ∧ RelDown R U∉𝓝 M
def RelSemi {Z : Type*} [TopologicalSpace Z] (R : Z→Z→Prop) : Prop :=
  ∀ M N K : Z, RelMax R M K → RelMax R N K → R M N ∨ R N M

theorem relMax_transfer {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A≃ₜB) (R : A→A→Prop) (S : B→B→Prop)
    (h : ∀ x y, S (e x) (e y)↔R x y) {M K : A} (hM : RelMax R M K) :
    RelMax S (e M) (e K) := by
  refine ⟨(h _ _).mpr hM.1,?_⟩
  intro L hML hLM hLK
  let L' := e.symm L
  have h1 : R M L' := (h _ _).mp (by simpa [L'] using hML)
  have h2 : ¬R L' M := fun H => hLM (by simpa [L'] using (h _ _).mpr H)
  have h3 : R L' K := (h _ _).mp (by simpa [L'] using hLK)
  obtain ⟨U,hU,hLU,hDown⟩ := hM.2 L' h1 h2 h3
  let V := e.symm ⁻¹' U
  refine ⟨V,hU.preimage e.symm.continuous,hLU,?_⟩
  intro hV
  apply hDown
  have hpre : (e ⁻¹' RelDown S V : Set A)∈𝓝 M :=
    e.continuous.continuousAt hV
  apply mem_of_superset hpre
  intro x hx
  obtain ⟨y,hy,hxy⟩ := hx
  exact ⟨e.symm y,hy,(h x (e.symm y)).mp (by simpa using hxy)⟩

theorem relSemi_iff {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A≃ₜB) (R : A→A→Prop) (S : B→B→Prop)
    (h : ∀ x y, S (e x) (e y)↔R x y) : RelSemi R↔RelSemi S := by
  have hs (x y : B) : R (e.symm x) (e.symm y)↔S x y := by
    simpa using (h (e.symm x) (e.symm y)).symm
  constructor
  · intro HR M N K hM hN
    have hM' := relMax_transfer e.symm S R hs hM
    have hN' := relMax_transfer e.symm S R hs hN
    exact (HR _ _ _ hM' hN').imp ((hs _ _).mp) ((hs _ _).mp)
  · intro HS M N K hM hN
    have hM' := relMax_transfer e R S h hM
    have hN' := relMax_transfer e R S h hN
    exact (HS _ _ _ hM' hN').imp ((h _ _).mp) ((h _ _).mp)

def SemiKelleySpace (Z : Type*) [TopologicalSpace Z] : Prop :=
  RelSemi (fun A B : ConnectedCompacts Z => A.val ≤ B.val)

theorem SemiKelley_exact (Y : Set H) : SemiKelleySpace Y↔SemiKelley Y := by
  have H := relSemi_iff (contHomeo Y) (fun A B : ConnectedCompacts Y => A.val ≤ B.val)
    (fun A B : Cont Y => A.val ≤ B.val) (contHomeo_order Y)
  have hEq (M K : Cont Y) : RelMax (fun A B : Cont Y => A.val ≤ B.val) M K ↔ MaximalLimit M K := by
    constructor
    · rintro ⟨h1,h2⟩
      refine ⟨h1,?_⟩
      intro L hML hLK
      exact h2 L (lt_iff_le_not_ge.mp hML).1 (lt_iff_le_not_ge.mp hML).2 hLK
    · rintro ⟨h1,h2⟩
      refine ⟨h1,?_⟩
      intro L hML hLM hLK
      exact h2 L (lt_iff_le_not_ge.mpr ⟨hML,hLM⟩) hLK
  simpa only [SemiKelleySpace,RelSemi,SemiKelley,hEq] using H

theorem no_intermediate_semikelley_space (Y : Set H) (hCY : Cset⊆Y) (hY : Y⊆Fullset) :
    ¬ SemiKelleySpace Y := fun h => no_intermediate_semikelley Y hCY hY ((SemiKelley_exact Y).mp h)

#print axioms fullHomeo
#print axioms contHomeo
#print axioms SemiKelley_exact
#print axioms no_intermediate_semikelley_space
end
end Spiral
