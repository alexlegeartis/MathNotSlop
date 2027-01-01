import Remainder
import Certificate
import BoxFix

namespace ASR
open Metric Set
open scoped NNReal

theorem row_bound (a b : ℝ) (u : Plane) (ha : |a|≤1/25) (hb : |b|≤1/25) :
    |a*u.1+b*u.2|≤(2/25:ℝ)*‖u‖ := by
  calc
    _ ≤ |a*u.1|+|b*u.2| := abs_add_le _ _
    _ ≤ (1/25:ℝ)*‖u‖+(1/25:ℝ)*‖u‖ := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul ha (norm_fst u) (abs_nonneg _) (by norm_num))
        (mul_le_mul hb (norm_snd u) (abs_nonneg _) (by norm_num))
    _ = _ := by ring

theorem linear_bound (u : Plane) : ‖u-matrix (R u)‖≤(2/25:ℝ)*‖u‖ := by
  obtain ⟨_,h11,h12,h21,h22⟩ := center_bounds
  rw [norm_le_iff]
  constructor
  · have hh := row_bound _ _ u h11 h12
    rw [←abs_neg]
    convert hh using 1
    simp [matrix,R]; ring
  · have hh := row_bound _ _ u h21 h22
    rw [←abs_neg]
    convert hh using 1
    simp [matrix,R]; ring

theorem T_sub (w v : Plane) :
    T w-T v = (w-v-matrix (R (w-v)))-matrix (F w-F v-R (w-v)) := by
  apply Prod.ext <;> simp [T,matrix] <;> ring

theorem contraction (w v : Plane) (hw : ‖w-center‖≤rho) (hv : ‖v-center‖≤rho) :
    ‖T w-T v‖≤(1/10:ℝ)*‖w-v‖ := by
  rw [T_sub]
  calc
    _ ≤ ‖w-v-matrix (R (w-v))‖+‖matrix (F w-F v-R (w-v))‖ := norm_sub_le _ _
    _ ≤ (2/25:ℝ)*‖w-v‖+(17/2:ℝ)*((125/2:ℝ)*rho*‖w-v‖) :=
      add_le_add (linear_bound _) ((matrix_bound _).trans
        (mul_le_mul_of_nonneg_left (remainder w v hw hv) (by norm_num)))
    _ ≤ _ := by
      unfold rho
      nlinarith [norm_nonneg (w-v)]

theorem center_move : ‖T center-center‖≤(1:ℝ)/10^7 := by
  have he : T center-center= -matrix (F center) := by
    simp [T,sub_eq_add_neg,add_comm]
  rw [he,norm_neg]
  calc
    _ ≤ (17/2:ℝ)*‖F center‖ := matrix_bound _
    _ ≤ (17/2:ℝ)*(1/10^8) :=
      mul_le_mul_of_nonneg_left center_bounds.1 (by norm_num)
    _ ≤ _ := by norm_num

theorem zero_exists : ∃ w : Plane, ‖w-center‖≤rho ∧ F w=0 := by
  have h := box_fix T center rho (by unfold rho; positivity) (1/10:ℝ≥0)
    (by norm_num) (fun x hx y hy ↦ by
      rw [dist_eq_norm,dist_eq_norm]
      apply contraction
      · simpa [mem_closedBall,dist_eq_norm] using hx
      · simpa [mem_closedBall,dist_eq_norm] using hy)
    (by rw [dist_eq_norm]; apply center_move.trans; norm_num [rho])
  obtain ⟨w,hw,hfix⟩ := h
  refine ⟨w,by simpa [mem_closedBall,dist_eq_norm] using hw, matrix_inj0 _ ?_⟩
  have e : w-matrix (F w)=w := hfix
  exact sub_eq_self.mp e

end ASR
