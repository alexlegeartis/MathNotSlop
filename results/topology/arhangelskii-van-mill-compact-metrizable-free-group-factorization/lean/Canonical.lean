import Markov
import Step
import Assembly
open Set TopologicalSpace FreeGroup Topology
open scoped Pointwise
namespace AVM
noncomputable section
variable {X : Type*} [TopologicalSpace X]
local instance canonicalTFG : TopologicalSpace (FreeGroup X) := (markovGT X).toTopologicalSpace
local instance canonicalGFG : IsTopologicalGroup (FreeGroup X) := (markovGT X).toIsTopologicalGroup
/-- The Hartman–Mycielski test group separates the words. The prior generic
separation lemma is from the independently existing TopologyByExample formalization. -/
theorem markovHausdorff [T35Space X] : T2Space (FreeGroup X) := by
  refine TopologyByExample.MarkovFree.t2Space_of_step_lifts (FreeGroup.closure_range_of X)
    (FreeGroup.of : ℕ → FreeGroup ℕ) ?_ ?_
  · intro r; exact ⟨FreeGroup.lift r,fun _=>FreeGroup.lift_apply_of⟩
  · intro f hf; exact ⟨FreeGroup.lift f,markov_lift hf,fun _=>FreeGroup.lift_apply_of⟩
variable [CompactSpace X] [MetrizableSpace X]
/-- The actual Markov topology on the abstract free group of a compact
metrizable space; the generator map is a closed embedding. -/
theorem markov_embed : IsClosedEmbedding (FreeGroup.of : X→FreeGroup X) := by
  haveI : T2Space (FreeGroup X) := markovHausdorff
  exact (markov_of (X:=X)).isClosedEmbedding FreeGroup.of_injective
/-- Arhangel'skii–van Mill's metrizable factorization in the canonical Markov group. -/
theorem markov_factorization :
    ∃ K Y : Set (FreeGroup X), IsCompact K ∧ IsSigmaCompact Y ∧ ZD Y ∧
      (∀ w∈K,length w≤2) ∧ K*Y=univ := by
  haveI : T2Space (FreeGroup X) := markovHausdorff
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact factorization (markov_of (X:=X))
end
end AVM
