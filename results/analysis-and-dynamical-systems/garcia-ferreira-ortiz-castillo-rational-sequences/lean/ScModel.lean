import Core
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.DiscreteSubset
open Set Filter Topology TopologicalSpace
namespace RationalSeq
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
/-- Set formulation of the nontrivial convergent sequences of Question 1.3. -/
def SequenceSet (S : Set X) : Prop :=
  S.Infinite ∧ S.Countable ∧ IsClosed S ∧ ∃ x ∈ S, IsDiscrete (S \ {x}) ∧
    ∀ U : Set X, IsOpen U → x∈U → (S \ U).Finite
lemma sequence_compact {S : Set X} (h : SequenceSet S) : IsCompact S := by
  obtain ⟨_,_,_,x,hx,_,hf⟩ := h
  apply isCompact_of_finite_subcover
  intro ι U ho hcov
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov hx)
  obtain ⟨t,ht⟩ := (hf _ (ho i) hi).isCompact.elim_finite_subcover U ho
    (sdiff_subset.trans hcov)
  classical
  refine ⟨insert i t,?_⟩
  intro y hy
  by_cases hu : y∈U i
  · exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_insert_self _ _,hu⟩⟩
  · obtain ⟨j,hj⟩ := mem_iUnion.mp (ht ⟨hy,hu⟩)
    obtain ⟨hj',hU⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_insert_of_mem hj',hU⟩⟩
lemma sc_model (S : K X) : S ∈ A 1 (univ : Set X) ↔ SequenceSet (S : Set X) := by
  constructor
  · intro h
    obtain ⟨_,hI,hF,hN⟩ := h
    obtain ⟨x,hx,hAcc⟩ := hI.exists_accPt_of_subset_isCompact S.isCompact subset_rfl
    have e : derivedSet (S : Set X) = {x} := by
      have hsub : ∀ {a b : X}, a ∈ derivedSet (S : Set X) → b ∈ derivedSet (S : Set X) → a=b := (Set.ncard_le_one_iff hF).mp hN
      apply Subset.antisymm
      · intro y hy
        exact mem_singleton_iff.mpr (hsub hy (mem_derivedSet.mpr hAcc))
      · exact singleton_subset_iff.mpr (mem_derivedSet.mpr hAcc)
    have hdis : IsDiscrete ((S : Set X) \ {x}) := by
      rw [isDiscrete_iff_discreteTopology]
      apply discreteTopology_of_noAccPts
      intro y hy hac
      have H : y ∈ derivedSet (S : Set X) := mem_derivedSet.mpr (hac.mono (principal_mono.mpr sdiff_subset))
      rw [e] at H
      exact hy.2 H
    have hcount : ((S : Set X) \ {x}).Countable :=
      (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hdis
    have hcount' : (S : Set X).Countable := (hcount.insert x).mono (by intro y hy; by_cases eq:y=x; exact Or.inl eq; exact Or.inr ⟨hy,eq⟩)
    refine ⟨hI,hcount',S.isCompact.isClosed,x,hx,hdis,?_⟩
    intro U ho hu
    by_contra hn
    obtain ⟨y,hy,hac⟩ := (show ((S : Set X) \ U).Infinite from hn).exists_accPt_of_subset_isCompact
      (S.isCompact.diff ho) subset_rfl
    have H : y ∈ derivedSet (S : Set X) := mem_derivedSet.mpr (hac.mono (principal_mono.mpr sdiff_subset))
    rw [e,mem_singleton_iff] at H
    exact hy.2 (H.symm ▸ hu)
  · rintro ⟨hI,hcount,hc,x,hx,hdis,hfin⟩
    have hsub : derivedSet (S : Set X) ⊆ {x} := by
      intro y hy
      by_contra hn
      have ne : y≠x := hn
      obtain ⟨U,V,hU,hV,hyU,hxV,hd⟩ := t2_separation ne
      have H := (mem_derivedSet.mp hy).nhds_inter (hU.mem_nhds hyU)
      have hd' : U ∩ (S : Set X) ⊆ (S : Set X) \ V := by
        rintro z ⟨hz,hzs⟩
        exact ⟨hzs,fun h => Set.disjoint_left.mp hd hz h⟩
      exact (Set.Infinite.of_accPt (H.mono (principal_mono.mpr hd'))) (hfin V hV hxV)
    have hf := (Set.finite_singleton x).subset hsub
    exact ⟨subset_univ _,hI,hf,by simpa using Set.ncard_le_ncard hsub (Set.finite_singleton x)⟩
end RationalSeq
