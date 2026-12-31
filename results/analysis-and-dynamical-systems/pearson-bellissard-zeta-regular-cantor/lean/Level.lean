import Mathlib.Topology.Instances.ENNReal.Lemmas
open Filter Topology Set
open scoped ENNReal
namespace PB
-- m = μ A, h = Hausdorff A, on A ⊆ {L=c}.
theorem level_mass {m h c : ℝ≥0∞} (hc : 0 < c) (hf : c < ⊤)
    (lo : ∀ q : ℝ≥0∞, 0 < q → q < c → q*h ≤ m)
    (hi : ∀ q : ℝ≥0∞, c < q → q < ⊤ → m ≤ q*h) : m = c*h := by
  have ht : ContinuousAt (fun q : ℝ≥0∞ => q*h) c :=
    ENNReal.continuousAt_mul_const (.inr hc.ne')
  haveI := nhdsGT_neBot_of_exists_gt ⟨⊤, hf⟩
  haveI := nhdsLT_neBot_of_exists_lt ⟨0, hc⟩
  apply le_antisymm
  · apply ge_of_tendsto (ht.continuousWithinAt (s := Ioi c)).tendsto
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hf)] with q hq hq'
    exact hi q hq hq'
  · apply le_of_tendsto (ht.continuousWithinAt (s := Iio c)).tendsto
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hc)] with q hq hq'
    exact lo q hq' hq
end PB
