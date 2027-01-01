import Base
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
namespace Synge
open Filter Topology Metric
noncomputable section
def normalSum (t : ℂ) (f : ℂ → ℂ) (z : ℂ) := ∑' n : ℕ, t^n*f (t^n*z)
theorem normal_analytic {f : ℂ → ℂ} {t : ℂ} (ht : ‖t‖ < 1)
    (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (normalSum t f) 0 ∧
    ∀ᶠ z in 𝓝 (0:ℂ), Summable (fun n : ℕ => t^n*f (t^n*z)) ∧
      normalSum t f z = f z + t * normalSum t f (t*z) := by
  let M := ‖f 0‖ + 1
  let D := ‖deriv f 0‖ + 1
  have H : ∀ᶠ z in 𝓝 (0:ℂ), AnalyticAt ℂ f z ∧ ‖f z‖ < M ∧ ‖deriv f z‖ < D :=
    hf.eventually_analyticAt.and ((hf.continuousAt.norm.eventually (gt_mem_nhds
      (show ‖f 0‖ < M by unfold M; linarith))).and
      (hf.deriv.continuousAt.norm.eventually (gt_mem_nhds
        (show ‖deriv f 0‖ < D by unfold D; linarith))))
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp H
  have hb (n : ℕ) (z : ℂ) (hz : z ∈ ball (0:ℂ) r) : t^n*z ∈ ball (0:ℂ) r := by
    rw [mem_ball,dist_zero_right,norm_mul,norm_pow]
    rw [mem_ball,dist_zero_right] at hz
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) ht.le)) hz
  have hg := summable_geometric_of_lt_one (norm_nonneg t) ht
  have hs (z : ℂ) (hz : z ∈ ball (0:ℂ) r) : Summable (fun n : ℕ => t^n*f (t^n*z)) := by
    apply Summable.of_norm_bounded (hg.mul_right M)
    intro n
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (hB (hb n z hz)).2.1.le (pow_nonneg (norm_nonneg _) _)
  let F (n : ℕ) (z : ℂ) := t^n*f (t^n*z)
  let G (n : ℕ) (z : ℂ) := t^n*(deriv f (t^n*z)*t^n)
  have hd (n : ℕ) (z : ℂ) (hz : z ∈ ball (0:ℂ) r) : HasDerivAt (F n) (G n z) z := by
    have hu : HasDerivAt (fun w : ℂ => t^n*w) (t^n) z := by
      simpa using (hasDerivAt_id' z).const_mul (t^n)
    exact (((hB (hb n z hz)).1.differentiableAt.hasDerivAt.comp z hu).const_mul (t^n))
  have hdB (n : ℕ) (z : ℂ) (hz : z ∈ ball (0:ℂ) r) : ‖G n z‖ ≤ ‖t‖^n * D := by
    unfold G
    rw [norm_mul,norm_mul,norm_pow]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (norm_nonneg _) _)
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht.le)).trans
      (hB (hb n z hz)).2.2.le
  have h0 := mem_ball_self (x := (0:ℂ)) hr
  constructor
  · have hdo : DifferentiableOn ℂ (normalSum t f) (ball 0 r) := by
      intro z hz
      exact (hasDerivAt_tsum_of_isPreconnected (g := F) (g' := G) (hg.mul_right D)
        isOpen_ball (convex_ball (0:ℂ) r).isPreconnected hd hdB h0 (hs 0 h0) hz).differentiableAt.differentiableWithinAt
    exact hdo.analyticAt (ball_mem_nhds _ hr)
  · filter_upwards [ball_mem_nhds (0:ℂ) hr] with z hz
    refine ⟨hs z hz,?_⟩
    unfold normalSum
    rw [(hs z hz).tsum_eq_zero_add, pow_zero,one_mul,one_mul,← tsum_mul_left]
    congr 1
    apply tsum_congr
    intro n
    rw [pow_succ]
    ring_nf
end
end Synge
