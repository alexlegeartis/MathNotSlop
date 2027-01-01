import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
open Real Filter Topology
lemma loglogGap : Tendsto (fun n : ℕ => log (log ((↑(n+1):ℝ))) - log (log (n:ℝ))) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht.inv_tendsto_atTop
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have h : 1 < (n:ℝ) := by exact_mod_cast hn
    exact sub_nonneg.mpr (Real.log_le_log (Real.log_pos h)
      (Real.log_le_log (by linarith) (by push_cast; linarith)))
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have h : 1 < (n:ℝ) := by exact_mod_cast hn
    have hp : 0 < (n:ℝ) := by linarith
    have hq := Real.log_pos h
    push_cast
    have hr := Real.log_pos (show 1 < (n:ℝ)+1 by linarith)
    rw [← Real.log_div hr.ne' hq.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hr hq)).trans ?_
    have hs : log ((n:ℝ)+1) - log (n:ℝ) ≤ 1 := by
      rw [← Real.log_div (by positivity) hp.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      exact sub_le_iff_le_add.mpr ((div_le_iff₀ hp).mpr (by linarith))
    change log ((n:ℝ)+1)/log (n:ℝ)-1≤(log (n:ℝ))⁻¹
    rw [inv_eq_one_div,sub_le_iff_le_add,div_le_iff₀ hq,add_mul,div_mul_cancel₀ _ hq.ne']
    linarith
