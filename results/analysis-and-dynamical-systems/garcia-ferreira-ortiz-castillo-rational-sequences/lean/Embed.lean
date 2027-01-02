import Core
open Set Filter Topology TopologicalSpace
namespace RationalSeq
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
variable {f : X → Y}
lemma derived_image_compact (hf : IsEmbedding f) {S : Set X} (hc : IsCompact S) :
    derivedSet (f '' S) = f '' derivedSet S := by
  apply subset_antisymm _ (hf.continuous.image_derivedSet hf.injective)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (isClosed_iff_derivedSet_subset _).mp
    (hc.image hf.continuous).isClosed hy
  refine ⟨x,mem_derivedSet.mpr (accPt_iff_nhds.mpr ?_),rfl⟩
  intro U hu
  rw [hf.toIsInducing.nhds_eq_comap] at hu
  obtain ⟨V,hv,hs⟩ := Filter.mem_comap.mp hu
  obtain ⟨_,⟨hw,⟨z,hz,rfl⟩⟩,hne⟩ := accPt_iff_nhds.mp (mem_derivedSet.mp hy) V hv
  exact ⟨z,⟨hs hw,hz⟩,fun e => hne (congrArg f e)⟩
lemma A_preimage (hf : IsEmbedding f) (n : ℕ) (F : Set Y) :
    NonemptyCompacts.map f hf.continuous ⁻¹' A n F = A n (f ⁻¹' F) := by
  ext S
  change (f '' (S : Set X) ⊆ F ∧ (f '' (S : Set X)).Infinite ∧
    (derivedSet (f '' (S : Set X))).Finite ∧ (derivedSet (f '' (S : Set X))).ncard ≤ n) ↔ _
  rw [derived_image_compact hf S.isCompact,image_subset_iff,infinite_image_iff hf.injective.injOn,
    finite_image_iff hf.injective.injOn,ncard_image_of_injective _ hf.injective]
  rfl
noncomputable def A_embedding_homeo (hf : IsEmbedding f) (n : ℕ) :
    ↥(A n (univ : Set X)) ≃ₜ ↥(A n (range f)) := by
  let g := NonemptyCompacts.map f hf.continuous
  have eq : g ⁻¹' A n (range f) = A n (univ : Set X) := by
    rw [show g = NonemptyCompacts.map f hf.continuous from rfl,A_preimage hf,preimage_range]
  have h : A n (range f) ⊆ range g := by
    change _ ⊆ range (NonemptyCompacts.map f hf.continuous)
    rw [NonemptyCompacts.range_map hf.toIsInducing]
    exact fun S hs => hs.1
  have e : g '' A n (univ : Set X) = A n (range f) := by
    rw [← eq,image_preimage_eq_of_subset h]
  exact (hf.nonemptyCompacts_map.homeomorphImage (A n (univ : Set X))).trans
    (Homeomorph.setCongr e)
end RationalSeq
