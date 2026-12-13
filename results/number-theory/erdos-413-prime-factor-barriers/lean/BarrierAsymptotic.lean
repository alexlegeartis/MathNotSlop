import BarrierRate
import Mathlib.Topology.Algebra.Order.Field
open Filter
open scoped Topology
namespace OSP.Erdos413

theorem log_rate_squeeze (A Q : ℕ → ℝ) (ε : ℝ)
    (h : ∀ δ > 0, ∀ᶠ n in atTop,
      0 < Q n ∧ Real.exp (-(ε/4+2*δ)*Q n) ≤ A n ∧
        A n ≤ Real.exp (-(ε/4-3*δ)*Q n)) :
    Tendsto (fun n => Real.log (A n) / Q n) atTop (𝓝 (-(ε/4))) := by
  apply Metric.tendsto_nhds.mpr
  intro d hd
  filter_upwards [h (d/5) (by linarith)] with n hn
  obtain ⟨hq, hl, hu⟩ := hn
  have ha := (Real.exp_pos _).trans_le hl
  have hll := Real.log_le_log (Real.exp_pos _) hl
  have huu := Real.log_le_log ha hu
  rw [Real.log_exp] at hll huu
  have ha1 := (le_div_iff₀ hq).2 hll
  have ha2 := (div_le_iff₀ hq).2 huu
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

#print axioms log_rate_squeeze
end OSP.Erdos413
