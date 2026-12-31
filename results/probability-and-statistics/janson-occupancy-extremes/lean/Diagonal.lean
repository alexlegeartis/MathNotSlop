import Mathlib.Analysis.SpecificLimits.Basic
import Discrete
open scoped ENNReal Topology
open Filter
namespace Janson
theorem diagonal_zero (B : ℕ → ℝ → ℝ≥0∞)
    (h : ∀ d : ℝ, 0 < d → Tendsto (fun n => B n d) atTop (𝓝 0)) :
    ∃ e : ℕ → ℝ, (∀ n, 0 < e n) ∧ Tendsto e atTop (𝓝 0) ∧
      Tendsto (fun n => B n (e n)) atTop (𝓝 0) := by
  classical
  let r (k : ℕ) := 1 / ((k:ℝ)+1)
  have rp (k : ℕ) : 0 < r k := by unfold r; positivity
  have rt : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have bt : Tendsto (fun k => ENNReal.ofReal (r k)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp rt
  let P (n k : ℕ) := k ≤ n ∧ B n (r k) < ENNReal.ofReal (r k)
  have ev (k : ℕ) : ∀ᶠ n in atTop, P n k :=
    (eventually_ge_atTop k).and ((h _ (rp k)).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr (rp k))))
  let j (n : ℕ) := Nat.findGreatest (P n) n
  have jt : Tendsto j atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [ev k] with n hn
    exact Nat.le_findGreatest hn.1 hn
  refine ⟨fun n => r (j n), fun n => rp _, rt.comp jt, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (bt.comp jt)
  · exact Eventually.of_forall (fun _ => bot_le)
  · filter_upwards [ev 0] with n hn
    have hj : P n (j n) := Nat.findGreatest_spec hn.1 hn
    exact hj.2.le
end Janson
