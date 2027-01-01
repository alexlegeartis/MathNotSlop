import NoLift
import ZeroFiber

namespace Mir
open Set Filter Topology

/-- The open-neighborhood formulation in Pareek's and Mir's definitions
is equivalent to the neighborhood-filter formulation used above. -/
theorem RLF_open_iff {A : Type*} [TopologicalSpace A] : RelLocFinite A ↔
    ∀ x : A, ∃ U : Set A, IsOpen U ∧ x∈U ∧ FinitelyLocated U := by
  constructor
  · intro h x
    obtain ⟨V,hV,hFL⟩ := h x
    obtain ⟨U,hUV,hU,hx⟩ := mem_nhds_iff.mp hV
    exact ⟨U,hU,hx,fun C hc hcl ↦ hFL C (hc.trans hUV) hcl⟩
  · intro h x
    obtain ⟨U,hU,hx,hFL⟩ := h x
    exact ⟨U,hU.mem_nhds hx,hFL⟩

/-- A direct instance contradicting the universal preservation assertion in
Pareek (2010), Theorem 3, with exactly the same RLF and Hausdorff hypotheses. -/
theorem preservation_counterexample : T2Space X ∧ RelLocFinite X ∧
    Function.Surjective seqMap ∧ Continuous seqMap ∧ IsOpenMap seqMap ∧ IsClosedMap seqMap ∧
    ¬ RelLocFinite Seq :=
  ⟨inferInstance,domain_RLF,seqMap_surj,seqMap_continuous,seqMap_open,seqMap_closed,seq_not_RLF⟩

end Mir
