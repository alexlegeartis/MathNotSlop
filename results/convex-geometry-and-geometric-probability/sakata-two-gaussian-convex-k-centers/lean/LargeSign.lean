import Large
namespace Sakata
open Real Set MeasureTheory
lemma Hform (t : ℝ) : H t = exp (-8*t^2) := by
  unfold H G
  congr 1
  ring
lemma Jbound : 1/8 ≤ J 0 ∧ J 0 ≤ 1 := by
  have je : J 0 = ∫ t in (-1:ℝ)..0, H t := by
    simp only [J,U,zero_sub,intervalIntegral.integral_same,intervalIntegral.integral_symm (0:ℝ) (-1)]
  rw [je]
  constructor
  · calc
      (1:ℝ)/8 = ∫ _ in (-1/4:ℝ)..0, (1/2:ℝ) := by
        rw [intervalIntegral.integral_const,smul_eq_mul]; norm_num
      _ ≤ ∫ t in (-1/4:ℝ)..0, H t := by
        apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const (hcH.intervalIntegrable _ _)
        intro t ht
        rw [Hform]
        nlinarith [Real.add_one_le_exp (-8*t^2),ht.1,ht.2,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.1) ht.2]
      _ ≤ _ := intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) le_rfl
        (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le) (hcH.intervalIntegrable _ _)
  · calc
      _ ≤ ∫ _ in (-1:ℝ)..0, (1:ℝ) := by
        apply intervalIntegral.integral_mono_on (by norm_num) (hcH.intervalIntegrable _ _) intervalIntegrable_const
        intro t _
        rw [Hform, Real.exp_le_one_iff]
        nlinarith [_root_.sq_nonneg t]
      _ = 1 := by rw [intervalIntegral.integral_const,smul_eq_mul]; norm_num
lemma largeSigns : 0 < L1 0 ∧ 0 < L2 0 := by
  have h4 : (5:ℝ) ≤ exp 4 := by linarith [Real.add_one_le_exp 4]
  have h8 : (25:ℝ) < exp 8 := by
    rw [show (8:ℝ)=4+4 by norm_num, exp_add]
    have h : (5:ℝ) < exp 4 := by
      rw [show (4:ℝ)=2+2 by norm_num, exp_add]
      nlinarith [Real.add_one_le_exp 2]
    nlinarith
  have hm : H (-1) < 1/25 := by
    rw [Hform,show (-8:ℝ)*(-1)^2 = -8 by norm_num, Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) h8
  have hz : H 0 = 1 := by simp [Hform]
  unfold L1 L2
  rw [zero_sub,hz]
  constructor <;> linarith [Jbound.1,Jbound.2]
end Sakata
