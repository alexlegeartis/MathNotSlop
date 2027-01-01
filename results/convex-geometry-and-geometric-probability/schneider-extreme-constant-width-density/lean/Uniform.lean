import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Instances.Real.Lemmas
open Set
namespace CW
theorem uniformOrigin {K : Set (ℝ × ℝ × ℝ)} (hk : IsCompact K)
    {F : ℝ × ℝ × ℝ → ℝ} (hf : ContinuousOn F K) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t h s : ℝ, (t,h,s) ∈ K → (t,0,0) ∈ K →
      |h| ≤ δ → |s| ≤ δ → |F (t,h,s) - F (t,0,0)| ≤ ε := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hk.uniformContinuousOn_of_continuous hf) ε he
  refine ⟨δ,hδ,?_⟩
  intro t h s hx hy hh hs
  rw [← Real.dist_eq]
  apply hu _ hx _ hy
  simp only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_le_iff]
  exact ⟨hδ.le,hh,hs⟩
end CW
