import Harmonic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Finset Filter Topology
namespace CFR
lemma harmonicLower (n : ℕ) :
    Real.log ((n:ℝ)+1) ≤ ∑ i ∈ range n, 1/((i:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have hp : 0 < (n:ℝ)+1 := by positivity
    have H := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1+1)/(n+1) by positivity)
    rw [Real.log_div (by positivity) hp.ne',add_div,div_self hp.ne'] at H
    linarith
lemma harmonicLimit :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, 1/((i:ℝ)+1)) / Real.log n) atTop (𝓝 1) := by
  have hL : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hU : Tendsto (fun n : ℕ => 1 / Real.log n + 1) atTop (𝓝 1) := by
    simpa only [one_div,zero_add,Pi.inv_apply] using hL.inv_tendsto_atTop.add (tendsto_const_nhds (x:=(1:ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hp : (1:ℝ)<n := by exact_mod_cast hn
    apply (one_le_div (Real.log_pos hp)).mpr
    exact (Real.log_le_log (zero_lt_one.trans hp) (by linarith : (n:ℝ)≤n+1)).trans (harmonicLower n)
  · filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
    change 0 < Real.log (n:ℝ) at hn
    have H := div_le_div_of_nonneg_right (harmonicBound n) hn.le
    rwa [add_div,div_self hn.ne'] at H
end CFR
