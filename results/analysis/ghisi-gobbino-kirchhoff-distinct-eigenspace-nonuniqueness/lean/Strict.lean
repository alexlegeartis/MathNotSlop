import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Set Filter Topology
namespace Departure
theorem strict_of_decay {S : ℝ → ℝ} {T c : ℝ} {k : ℕ}
    (hc : 0 < c) (hs : ContinuousOn S (Icc 0 T))
    (hder : ∀ t ∈ Ioo 0 T, deriv S t ≤ -c*t^(k+1)) :
    StrictAntiOn S (Icc 0 T) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hs
  rw [interior_Icc]
  intro t ht
  exact (hder t ht).trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (pow_pos ht.1 _))

theorem eventual_decay {S : ℝ → ℝ} {L : ℝ} {k : ℕ} (hL : L < 0)
    (h : Tendsto (fun t => deriv S t / t^(k+1)) (𝓝[>] 0) (𝓝 L)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), deriv S t ≤ -c*t^(k+1) := by
  obtain ⟨u,hlu,hu⟩ := exists_between hL
  refine ⟨-u, neg_pos.mpr hu, ?_⟩
  filter_upwards [h.eventually (gt_mem_nhds hlu),self_mem_nhdsWithin] with t ht ht0
  rw [neg_neg]
  exact ((div_lt_iff₀ (pow_pos (show 0 < t from ht0) (k+1))).mp ht).le
end Departure
