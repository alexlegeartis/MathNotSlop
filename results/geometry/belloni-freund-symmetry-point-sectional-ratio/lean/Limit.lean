import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
namespace BF
open Filter Topology
theorem upper_limit {w : ℝ} (hw : 0 < w) (m : ℕ) :
    Tendsto (fun d : ℕ => (1 + 1/((d:ℝ)+1)) * w ^ ((d:ℝ)/((m:ℝ)+d))) atTop (𝓝 w) := by
  have ht : Tendsto (fun d : ℕ => (m:ℝ)+d) atTop atTop :=
    tendsto_atTop_mono (fun d => le_add_of_nonneg_left (Nat.cast_nonneg m))
      tendsto_natCast_atTop_atTop
  have he : Tendsto (fun d : ℕ => (d:ℝ)/((m:ℝ)+d)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub (((tendsto_const_nhds (x := (m:ℝ))).div_atTop ht))
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with d hd
    change 1 - (m:ℝ)/((m:ℝ)+d) = _
    change 0 < (m:ℝ)+d at hd
    field_simp
    <;> ring
  have h := ((tendsto_const_nhds (x := (1:ℝ))).add
    tendsto_one_div_add_atTop_nhds_zero_nat).mul
      ((tendsto_const_nhds (x := w)).rpow he (.inl hw.ne'))
  simpa using h

theorem nine_bound :
    ((1 + (1:ℝ)/20) * ((2:ℝ)/5)^((4:ℝ)/(4+4)))^2 < 4/9 := by
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2/5)]
  norm_num
end BF
