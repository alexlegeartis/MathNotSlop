import Mapping

namespace Mir
open Set Filter Topology

/-- In a Hausdorff relatively locally finite space an injective sequence cannot converge. -/
theorem no_injective_sequence {A : Type*} [TopologicalSpace A] [T2Space A]
    (hr : RelLocFinite A) (v : ℕ→A) (hv : Function.Injective v) (a : A) :
    ¬ Tendsto v atTop (𝓝 a) := by
  intro ht
  obtain ⟨U,hU,hFL⟩ := hr a
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually hU)
  let w : ℕ→A := fun n ↦ v (n+N)
  have hw : Tendsto w atTop (𝓝 a) := ht.comp (tendsto_add_atTop_nat N)
  have hinj : Function.Injective w := by
    intro i j h
    have e := hv h
    omega
  have hclosed : IsClosed (insert a (range w)) := hw.isCompact_insert_range.isClosed
  have hsub : insert a (range w) ⊆ U := by
    intro b hb
    rcases mem_insert_iff.mp hb with rfl|hb
    · exact mem_of_mem_nhds hU
    · obtain ⟨n,rfl⟩ := hb
      exact hN _ (Nat.le_add_left _ _)
  exact (Set.infinite_range_of_injective hinj)
    ((hFL _ hsub hclosed).subset (subset_insert _ _))

theorem seq_tendsto : Tendsto Seq.point atTop (𝓝 Seq.lim) := by
  rw [tendsto_def]
  intro V hV
  obtain ⟨U,hUV,hU,hlim⟩ := mem_nhds_iff.mp hV
  obtain ⟨N,hN⟩ := (seq_open_iff U).mp hU hlim
  exact eventually_atTop.mpr ⟨N,fun n hn ↦ hUV (hN n hn)⟩

/-- The injective convergent sequence in the target has no convergent lift
on its same natural-number index set. This directly contradicts the
unqualified precise-net-covering assertion of Pareek (2010), Lemma 1. -/
theorem seq_no_lift : ¬ ∃ (v : ℕ→X) (a : X),
    Tendsto v atTop (𝓝 a) ∧ (∀ n,seqMap (v n)=Seq.point n) := by
  rintro ⟨v,a,ht,hv⟩
  apply no_injective_sequence domain_RLF v _ a ht
  intro i j hij
  exact Seq.point.inj ((hv i).symm.trans ((congrArg seqMap hij).trans (hv j)))

end Mir
