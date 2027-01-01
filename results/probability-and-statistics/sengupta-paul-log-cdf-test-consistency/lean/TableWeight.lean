import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.LeftRight
import Mathlib.Tactic.Linarith
open Real Filter Topology Set
namespace SP
noncomputable section
def tableW (u : ℝ) := if 0 < u then (max 1 (-log u))⁻¹ else 0
@[simp] lemma tableW_zero : tableW 0 = 0 := by simp [tableW]
lemma tableW_pos {u : ℝ} (h : 0 < u) : 0 < tableW u := by
  rw [tableW,if_pos h]
  exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
lemma tableW_nonneg (u : ℝ) : 0 ≤ tableW u := by
  by_cases h : 0 < u
  · exact (tableW_pos h).le
  · simp [tableW,h]
lemma tableW_formula {u : ℝ} (h : u ∈ Ioo (0:ℝ) 1) :
    tableW u = min 1 (-1/log u) := by
  have hp := neg_pos.mpr (log_neg h.1 h.2)
  rw [tableW,if_pos h.1,show -1/log u = (-log u)⁻¹ by simp [div_eq_mul_inv]]
  rcases le_total 1 (-log u) with H|H
  · rw [max_eq_right H,min_eq_right ((inv_le_one₀ hp).mpr H)]
  · rw [max_eq_left H,inv_one,min_eq_left ((one_le_inv₀ hp).mpr H)]
lemma tableW_cont : Continuous tableW := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases lt_trichotomy x 0 with hx|hx|hx
  · apply (show ContinuousAt (fun _ : ℝ => (0:ℝ)) x from continuousAt_const).congr
    filter_upwards [gt_mem_nhds hx] with u hu
    simp [tableW,hu.not_gt]
  · subst x
    rw [continuousAt_iff_continuous_left'_right']
    constructor
    · unfold ContinuousWithinAt
      rw [tableW_zero]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with u hu
      simp [tableW,(show u < 0 from hu).not_gt]
    · unfold ContinuousWithinAt
      rw [tableW_zero]
      have ht : Tendsto (fun u : ℝ => -log u) (𝓝[>] 0) atTop :=
        tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
      have H : Tendsto tableW (𝓝[>] 0) (𝓝 0) := by
        apply (tendsto_inv_atTop_zero.comp ht).congr'
        filter_upwards [self_mem_nhdsWithin,ht.eventually (eventually_ge_atTop 1)] with u hu he
        change 1 ≤ -log u at he
        simp [Function.comp_def,tableW,show 0 < u from hu,max_eq_right he]
      exact H
  · have h : ContinuousAt (fun u : ℝ => (max 1 (-log u))⁻¹) x :=
      (continuousAt_const.max (continuousAt_log hx.ne').neg).inv₀
        (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    apply h.congr
    filter_upwards [lt_mem_nhds hx] with u hu
    simp [tableW,hu]
end
end SP
