import Dilog
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
open Real Filter Set
open scoped Topology
namespace Strauch
lemma logpair_zero :
    Tendsto (fun z : ℝ => log z * log (1+z)) (𝓝[>] 0) (𝓝 0) := by
  have H : Tendsto (fun z:ℝ => |z*log z|) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.abs.continuousWithinAt
      (x := (0:ℝ)) (s := Ioi 0)).tendsto
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ H
  filter_upwards [self_mem_nhdsWithin] with z hz
  change 0 < z at hz
  have h : 0 ≤ log (1+z) := Real.log_nonneg (by linarith)
  rw [abs_mul,abs_mul,abs_of_nonneg h,abs_of_pos hz,mul_comm z]
  have hl := Real.log_le_sub_one_of_pos (show 0<1+z by linarith)
  have hle : log (1+z) ≤ z := by linarith
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
end Strauch
