import Threshold
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
open Filter
namespace Blocks
lemma dyadic_sum :
    Summable (fun r : ℕ => 2*Real.exp (-(g (2^r)^2)/(2*((2^(r+1):ℕ):ℝ)))) := by
  apply Summable.of_norm_bounded_eventually
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).mul_left (2/(Real.log 2)^2))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hx := llog_ge (2^r)
  have ht : 0 < shift := Real.exp_pos _
  have hb : (r:ℝ)*Real.log 2 ≤ Real.log (((2^r:ℕ):ℝ)+shift) := by
    have H := Real.log_le_log (show 0<((2^r:ℕ):ℝ) by positivity)
      (le_add_of_nonneg_right ht.le : ((2^r:ℕ):ℝ) ≤ _)
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] using H
  have hu := Real.log_le_log (by positivity) hb
  change Real.log _ ≤ llog (2^r) at hu
  have he : -(g (2^r)^2)/(2*((2^(r+1):ℕ):ℝ)) = -(9/4)*llog (2^r) := by
    rw [g,mul_pow,Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (by linarith)),pow_succ]
    push_cast
    field_simp
    <;> ring
  rw [Real.norm_eq_abs,abs_of_pos (by positivity),he]
  calc
    _ ≤ 2*Real.exp (-(2*Real.log ((r:ℝ)*Real.log 2))) := by
      gcongr; linarith
    _ = _ := by
      rw [Real.exp_neg,two_mul (Real.log _),Real.exp_add,Real.exp_log (by positivity)]
      field_simp
      <;> ring
end Blocks
