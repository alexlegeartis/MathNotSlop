import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.Linarith
namespace Stroethoff
open Set Filter Topology
lemma bounded_quotient {s : Set ℂ} (hs : IsOpen s) {w : ℂ} (hw : w ∈ s)
    {F : ℂ → ℂ} (ha : AnalyticOnNhd ℂ F s) {B : ℝ} (hb : ∀ z ∈ s, ‖F z‖ ≤ B) :
    ∃ Q : ℂ → ℂ, AnalyticOnNhd ℂ Q s ∧ (∃ C : ℝ, ∀ z ∈ s, ‖Q z‖ ≤ C) ∧
      ∀ z ∈ s, (z-w)*Q z = F z-F w := by
  let Q := dslope F w
  have hq : DifferentiableOn ℂ Q s :=
    (Complex.differentiableOn_dslope (hs.mem_nhds hw)).mpr ha.differentiableOn
  have he (z : ℂ) : (z-w)*Q z = F z-F w := by
    simpa only [smul_eq_mul] using sub_smul_dslope F w z
  refine ⟨Q,hq.analyticOnNhd hs,?_,fun z _ => he z⟩
  have hc := (hq.differentiableAt (hs.mem_nhds hw)).continuousAt.norm
  have hn : {z | ‖Q z‖ < ‖Q w‖+1} ∈ 𝓝 w :=
    hc (gt_mem_nhds (by linarith : ‖Q w‖ < ‖Q w‖+1))
  obtain ⟨r,hr,hsu⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨max (‖Q w‖+1) ((B+B)/r),?_⟩
  intro z hz
  by_cases h : dist z w < r
  · exact le_max_of_le_left (le_of_lt (show ‖Q z‖ < ‖Q w‖+1 from hsu h))
  · apply le_max_of_le_right
    apply (le_div_iff₀ hr).mpr
    rw [dist_eq_norm] at h
    calc
      _ ≤ ‖Q z‖ * ‖z-w‖ := mul_le_mul_of_nonneg_left (le_of_not_gt h) (norm_nonneg _)
      _ = ‖F z-F w‖ := by rw [mul_comm,← norm_mul,he]
      _ ≤ B+B := (norm_sub_le _ _).trans (add_le_add (hb z hz) (hb w hw))
end Stroethoff
