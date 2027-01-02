import Mathlib.Analysis.Normed.Lp.lpSpace
open TopologicalSpace Set Filter Topology
namespace Sofi
lemma sep_lp (E : ℕ → Type*) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, SecondCountableTopology (E i)] {p : ENNReal} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) : SeparableSpace (lp E p) := by
  classical
  let F : Finset ℕ → (∀ i, E i) → lp E p :=
    fun s x => ∑ i ∈ s, lp.single p i (x i : E i)
  have hc (s : Finset ℕ) : Continuous (F s) := by
    unfold F
    refine continuous_finsetSum _ (fun i _ => ?_)
    exact (lp.singleContinuousAddMonoidHom E p i).continuous.comp (continuous_apply i)
  have hs : IsSeparable (⋃ s, Set.range (F s)) :=
    IsSeparable.iUnion (fun s => isSeparable_range (hc s))
  apply isSeparable_univ_iff.mp
  apply hs.closure.mono
  intro x _
  apply mem_closure_of_tendsto (lp.hasSum_single hp x)
  exact Eventually.of_forall fun s => Set.mem_iUnion.mpr ⟨s, (x : ∀ i, E i), rfl⟩
end Sofi
