import Mathlib.Topology.MetricSpace.HausdorffDistance
open Metric
namespace BCZ
theorem relative_time {K : Type} [MetricSpace K] {B : Set K} (hb : IsClosed B)
    {u : K → ℝ} (hu : Continuous u) (hp : ∀ x, 0 < u x) :
    ∃ t : K → ℝ, Continuous t ∧ ∀ x, 0 ≤ t x ∧ t x ≤ u x ∧ (t x = 0 ↔ x ∈ B) := by
  by_cases h : B.Nonempty
  · refine ⟨fun x => min (u x) (infDist x B), hu.min (continuous_infDist_pt _), fun x =>
      ⟨le_min (hp x).le infDist_nonneg, min_le_left _ _, ?_⟩⟩
    constructor
    · intro e
      by_contra hn
      exact (lt_min (hp x) ((hb.notMem_iff_infDist_pos h).mp hn)).ne e.symm
    · intro hx
      change min (u x) (infDist x B) = 0
      rw [infDist_zero_of_mem hx, min_eq_right (hp x).le]
  · refine ⟨u,hu,fun x => ⟨(hp x).le,le_rfl,?_⟩⟩
    exact iff_of_false (hp x).ne' (fun hx => h ⟨x,hx⟩)
end BCZ
