import TopologyBridge
import HistoricalCategory
open Filter Set Topology
namespace FKHyper
noncomputable section

/-- Baire repair also holds directly in the historical binary-decimal convention. -/
theorem historical_repaired (bk : BKInclusion) (E : Submodule ℂ Seq)
    (hf : HasFK E) (hE : ∀ x,finiteSeq x→x∈E)
    (hb : BaireMeasurableSet (binaryReal '' (rawSlice E \ eventuallyZero)))
    (hn : ¬ IsMeagre (binaryReal '' (rawSlice E \ eventuallyZero))) :
    ∀ x,BddSeq x→x∈E :=
  repaired_conjecture bk E hf hE (historical_BP_pull _ hb)
    (fun h => hn ((historical_category_iff _).2 h))

theorem historical_slice_not_baire (i j : ℕ) (hij : i≠j) :
    ¬ BaireMeasurableSet
      (binaryReal '' (rawSlice (rawHyper i j) \ eventuallyZero)) :=
  fun h => slice_not_baire i j hij (historical_BP_pull _ h)


/-- The actual subset of the historical interval (0,1] with its relative
topology, rather than only the corresponding subset of the ambient line. -/
def historicalSlice (E : Submodule ℂ Seq) : Set (Ioc (0:ℝ) 1) :=
  Subtype.val ⁻¹' (binaryReal '' (rawSlice E \ eventuallyZero))

lemma historicalSlice_image (E : Submodule ℂ Seq) :
    Subtype.val '' historicalSlice E = binaryReal '' (rawSlice E \ eventuallyZero) := by
  ext r
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · intro h
    exact ⟨⟨r,real_nonterminating_range _ h⟩,h,rfl⟩

theorem conjecture2_literal_historical :
    ∃ E : Submodule ℂ Seq, HasFK E ∧
      (∀ x,finiteSeq x→x∈E) ∧ (∀ x∈E,BddSeq x) ∧
      (∃ x : Seq,BddSeq x ∧ x∉E) ∧ ¬ IsMeagre (historicalSlice E) := by
  obtain ⟨E,hf,hfin,hbdd,hproper,hn,_⟩ := conjecture2_real_category
  refine ⟨E,hf,hfin,hbdd,hproper,fun h => hn ?_⟩
  have H := Topology.IsInducing.subtypeVal.isMeagre_image h
  rwa [historicalSlice_image E] at H

end
end FKHyper

#print axioms FKHyper.blocks_partition
#print axioms FKHyper.block_infinite
#print axioms FKHyper.chi_tendsto
#print axioms FKHyper.chi_bound
#print axioms FKHyper.character_mul
#print axioms FKHyper.character_one
#print axioms FKHyper.character_star
#print axioms FKHyper.chi_convergent
#print axioms FKHyper.hyper_closed
#print axioms FKHyper.quotientEquiv
#print axioms FKHyper.hyper_one
#print axioms FKHyper.hyper_mul
#print axioms FKHyper.hyper_star
#print axioms FKHyper.family_properties
#print axioms FKHyper.rawHyper_bk
#print axioms FKHyper.conjecture1_literal
#print axioms FKHyper.conjecture1_counterexample
#print axioms FKHyper.slice_nonmeagre
#print axioms FKHyper.slice_compl_nonmeagre
#print axioms FKHyper.conjecture2_counterexample
#print axioms FKHyper.conjecture2_real_category
#print axioms FKHyper.complex_literal_counterexample
#print axioms FKHyper.real_literal_counterexample
#print axioms FKHyper.real_counterexample
#print axioms FKHyper.binaryReal_injOn
#print axioms FKHyper.historical_category_iff
#print axioms FKHyper.historical_BP_pull
#print axioms FKHyper.rawSlice_span
#print axioms FKHyper.repaired_conjecture
#print axioms FKHyper.repaired_literal
#print axioms FKHyper.repaired_iff
#print axioms FKHyper.historical_repaired
#print axioms FKHyper.slice_not_baire
#print axioms FKHyper.historical_slice_not_baire
#print axioms FKHyper.conjecture2_literal_historical
