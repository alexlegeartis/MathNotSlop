import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
open Filter Set
open scoped Topology ContDiff
namespace SchurSupport
theorem tail_bound {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {R c : ℝ} (ht : ∀ x, R < |x| → f x = c) (k : ℕ) :
    ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ B := by
  have hc : Continuous (fun x => ‖iteratedFDeriv ℝ k f x‖) :=
    (hf.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)).norm
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := -R) (b := R)).bddAbove_image hc.continuousOn
  refine ⟨max B |c|, fun x => ?_⟩
  rcases le_or_gt |x| R with h|h
  · exact (hB (mem_image_of_mem _ (show x ∈ Icc (-R) R from abs_le.mp h))).trans (le_max_left _ _)
  · have he : f =ᶠ[𝓝 x] (fun _ => c) :=
      (continuous_abs.continuousAt.eventually (lt_mem_nhds h)).mono fun y hy => ht y hy
    rw [(he.iteratedFDeriv ℝ k).self_of_nhds]
    refine le_trans ?_ (le_max_right B |c|)
    by_cases hz : k = 0
    · subst k; simp [norm_iteratedFDeriv_zero]
    · rw [iteratedFDeriv_const_of_ne hz]
      simp
end SchurSupport
