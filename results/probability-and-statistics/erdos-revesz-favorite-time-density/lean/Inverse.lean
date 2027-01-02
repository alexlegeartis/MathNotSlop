import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
open Filter Topology
theorem inverse_count_growth (k ν : ℕ → ℕ) (hk : ∀ j, k (ν j) = j)
    (hle : ∀ j, j ≤ ν j)
    (hzero : Tendsto (fun n => (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun j => (ν j : ℝ) / (j : ℝ)) atTop atTop := by
  have ht : Tendsto ν atTop atTop := tendsto_atTop_mono hle tendsto_id
  apply tendsto_atTop.2
  intro b
  have hb : 0 < |b| + 1 := by positivity
  filter_upwards [(hzero.comp ht).eventually (gt_mem_nhds (one_div_pos.mpr hb)),
    eventually_gt_atTop 0] with j hj hpos
  change (k (ν j) : ℝ) / (ν j : ℝ) < 1 / (|b|+1) at hj
  rw [hk] at hj
  have hv : 0 < (ν j : ℝ) := by exact_mod_cast (hpos.trans_le (hle j))
  have hJ : 0 < (j : ℝ) := by exact_mod_cast hpos
  have h := (div_lt_div_iff₀ hv hb).mp hj
  apply le_trans (le_abs_self b)
  apply (le_div_iff₀ hJ).mpr
  nlinarith
