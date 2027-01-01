import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Sequences
open Filter Metric
open scoped Topology
namespace DiskEscape
lemma escape {x : ℕ → ℂ} {r : ℕ → ℝ} {ψ : ℂ → ℂ}
    (hx : ∀ n, ‖x n‖ < 1) (hr : Tendsto r atTop (𝓝 1))
    (hfix : ∀ n, x n = (r n : ℂ) * ψ (x n))
    (hc : ∀ z, ‖z‖ < 1 → ContinuousAt ψ z)
    (hn : ∀ z, ‖z‖ < 1 → z ≠ ψ z) :
    Tendsto (fun n => ‖x n‖) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨?_,fun b hb => Eventually.of_forall fun n => (hx n).trans hb⟩
  intro b hb
  by_contra h
  have hf : ∃ᶠ n in atTop, x n ∈ closedBall (0 : ℂ) b := by
    simpa only [mem_closedBall, dist_zero_right, not_lt] using (Filter.not_eventually.mp h)
  obtain ⟨z,hz,φ,hφ,ht⟩ := (isCompact_closedBall (0 : ℂ) b).tendsto_subseq' hf
  have hz1 : ‖z‖ < 1 := lt_of_le_of_lt (by simpa using hz : ‖z‖ ≤ b) hb
  have hrc : Tendsto (fun n => (r (φ n) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    simpa only [Complex.ofReal_one,Function.comp_def] using (hr.comp hφ.tendsto_atTop).ofReal
  have he := hrc.mul ((hc z hz1).tendsto.comp ht)
  rw [one_mul] at he
  apply hn z hz1
  exact tendsto_nhds_unique ht (he.congr' (Eventually.of_forall fun n => (hfix (φ n)).symm))
end DiskEscape
