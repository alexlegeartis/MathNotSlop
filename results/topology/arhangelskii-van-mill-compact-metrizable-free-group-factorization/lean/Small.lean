import Mathlib.Topology.Separation.Lemmas
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.GroupTheory.FreeGroup.Basic
open Set TopologicalSpace
namespace SmallWords
theorem small {X : Type*} [Countable X] : Countable (FreeGroup X) := by
  have h : Function.Surjective (FreeGroup.mk (α:=X)) := by
    intro x
    induction x using Quot.inductionOn with
    | _ w => exact ⟨w,rfl⟩
  exact Function.Surjective.countable h
theorem clopen_basis (G : Type*) [TopologicalSpace G] [CompletelyRegularSpace G] [Countable G] :
    IsTopologicalBasis {s : Set G | IsClopen s} :=
  CompletelyRegularSpace.isTopologicalBasis_clopens_of_cardinalMk_lt_continuum
    ((Cardinal.mk_le_aleph0_iff.mpr inferInstance).trans_lt Cardinal.aleph0_lt_continuum)
theorem sigma (G : Type*) [TopologicalSpace G] [Countable G] : IsSigmaCompact (univ : Set G) := by
  have h : (⋃ g : G, ({g} : Set G)) = univ := by ext x; simp
  rw [← h]
  exact isSigmaCompact_iUnion_of_isCompact _ (fun _ => isCompact_singleton)
end SmallWords
