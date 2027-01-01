import Tail
import Mathlib.Analysis.Convolution

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Strauch
noncomputable section

def diff (g : ℝ → ℝ) (t : ℝ) : ℝ := g t - g (t-1)
def H : ℕ → ℝ → ℝ
  | 0 => fun x => if 0 < x then 1 else 0
  | n+1 => fun x => (n+1 : ℕ) * R (diff (H n)) x

theorem H_succ (n : ℕ) (x : ℝ) : H (n+1) x = (n+1 : ℕ) * R (diff (H n)) x := rfl
theorem diff_meas (g : ℝ → ℝ) (h : Measurable g) : Measurable (diff g) :=
  h.sub (h.comp (measurable_id.sub measurable_const))

theorem H_meas (n : ℕ) : Measurable (H n) := by
  induction n with
  | zero => exact Measurable.ite measurableSet_Ioi measurable_const measurable_const
  | succ n ih =>
    change Measurable (fun x => (n+1 : ℕ) * R (diff (H n)) x)
    exact measurable_const.mul (R_measurable _ (diff_meas _ ih))

theorem H_zero_nonpos (n : ℕ) (x : ℝ) (hx : x ≤ 0) : H n x = 0 := by
  cases n with
  | zero => simp [H,not_lt.mpr hx]
  | succ n => simp [H_succ,R_zero_nonpos _ _ hx]

theorem diff_H0 : diff (H 0) = (Ioc 0 1).indicator (fun _ => 1) := by
  ext t
  by_cases ht : 0 < t
  · by_cases ht' : 1 < t
    · simp [diff,H,ht,show 0 < t-1 by linarith,show ¬ t ≤ 1 by linarith]
    · simp [diff,H,ht,show ¬ 0 < t-1 by linarith,not_lt.mp ht']
  · simp [diff,H,ht,show ¬ 0 < t-1 by linarith]

theorem diff_zero_nonpos (n : ℕ) (t : ℝ) (ht : t ≤ 0) : diff (H n) t = 0 := by
  simp [diff,H_zero_nonpos n t ht,H_zero_nonpos n (t-1) (by linarith : t-1 ≤ 0)]

theorem diff_pos1_integrable : Integrable (diff (H 0)) volume := by
  rw [diff_H0]
  exact (integrableOn_const (measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc

theorem diff_integrable {g : ℝ → ℝ} (hi : Integrable g volume) : Integrable (diff g) volume := by
  exact hi.sub (hi.comp_sub_right 1)

theorem H_integrable (n : ℕ) : Integrable (H (n+1)) volume := by
  induction n with
  | zero =>
    change Integrable (fun x => ((0+1 : ℕ) : ℝ) * R (diff (H 0)) x) volume
    exact (R_integrable _ (diff_meas _ (H_meas 0)) diff_pos1_integrable).const_mul _
  | succ n ih =>
    exact (R_integrable _ (diff_meas _ (H_meas (n+1))) (diff_integrable ih)).const_mul _

theorem diffH_integrable (n : ℕ) : Integrable (diff (H n)) volume := by
  cases n with
  | zero => exact diff_pos1_integrable
  | succ n => exact diff_integrable (H_integrable n)

theorem H_zero_above (n : ℕ) (x : ℝ) (hx : (n+1 : ℕ) ≤ x) : H (n+1) x = 0 := by
  induction n generalizing x with
  | zero =>
    rw [H_succ]
    have hR : R (diff (H 0)) x = 0 := by
      unfold R
      apply integral_eq_zero_of_ae
      filter_upwards with t
      unfold K
      split_ifs with h
      · rw [diff_H0,indicator_of_notMem]
        · simp
        · intro ht; have hxt := h.2; norm_num at hx; linarith [ht.2]
      · rfl
    simp [hR]
  | succ n ih =>
    rw [H_succ]
    have hR := R_zero_above (diff (H (n+1))) ((n+1+1 : ℕ) : ℝ) (fun t ht => by
      unfold diff
      rw [ih t (by push_cast at ht ⊢; linarith),ih (t-1) (by push_cast at ht ⊢; linarith),sub_self]) x hx
    simp [hR]

theorem H_eq_rec (n : ℕ) (x : ℝ) (hx : 0 < x) (hxb : x < ((n+1 : ℕ) : ℝ)) :
    H (n+1) x = (n+1 : ℕ) * ∫ t in x..((n+1 : ℕ) : ℝ), diff (H n) t / t := by
  rw [H_succ]
  congr 1
  have hb : ∀ t > ((n+1 : ℕ) : ℝ), diff (H n) t = 0 := by
    intro t ht
    cases n with
    | zero =>
      rw [diff_H0,indicator_of_notMem]
      intro h; norm_num at ht; linarith [h.2]
    | succ n =>
      unfold diff
      rw [H_zero_above n t (by push_cast at ht ⊢; linarith),
        H_zero_above n (t-1) (by push_cast at ht ⊢; linarith),sub_self]
  exact R_eq_tail _ _ _ hx hxb hb

theorem LT_integrable (g : ℝ → ℝ) (p : ℝ) (hp : 0 ≤ p) (h : Integrable g volume) :
    Integrable (fun x => weight p x * g x) volume := by
  apply h.mono
  · exact ((show Continuous (weight p) by unfold weight; fun_prop).aestronglyMeasurable.mul h.aestronglyMeasurable)
  · filter_upwards with x
    rw [norm_mul,show ‖weight p x‖ = weight p x from Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (weight_le p x hp)

theorem LT_shift (g : ℝ → ℝ) (hzero : ∀ t ≤ 0, g t = 0) (p : ℝ) :
    LT (fun t => g (t-1)) p = Real.exp (-p) * LT g p := by
  unfold LT
  rw [← integral_const_mul, ← integral_sub_right_eq_self (fun x : ℝ => Real.exp (-p) * (weight p x * g x)) 1]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ≤ 1
  · rw [hzero (x-1) (by linarith)]
    ring
  · have hx' : 0 ≤ x-1 := by linarith
    have hx'' : 0 ≤ x := by linarith
    simp only [weight,max_eq_left hx',max_eq_left hx'']
    rw [← mul_assoc,← Real.exp_add]
    congr 2
    ring

theorem LT_diff (g : ℝ → ℝ) (hzero : ∀ t ≤ 0, g t = 0) (hi : Integrable g volume)
    (p : ℝ) (hp : 0 ≤ p) :
    LT (diff g) p = (1-Real.exp (-p)) * LT g p := by
  unfold diff
  have h : LT (fun x => g x - g (x-1)) p = LT g p - LT (fun x => g (x-1)) p := by
    simp_rw [LT,mul_sub]
    exact integral_sub (LT_integrable g p hp hi) (LT_integrable _ p hp (hi.comp_sub_right 1))
  rw [h,LT_shift g hzero]
  ring

theorem LT_diff0 (p : ℝ) (hp : 0 < p) :
    LT (diff (H 0)) p = (1-Real.exp (-p))/p := by
  unfold LT
  rw [diff_H0]
  have hEq : (fun x => weight p x * (Ioc 0 1).indicator (fun _ => (1:ℝ)) x) =
    (Ioc 0 1).indicator (fun x => Real.exp (-p*x)) := by
    ext x; by_cases h : x ∈ Ioc (0:ℝ) 1
    · simp [h,weight,max_eq_left h.1.le]
    · simp [h]
  rw [hEq,integral_indicator measurableSet_Ioc,integral_Ioc_eq_integral_Ioo,integral_exp_segment p 1 hp.ne' (by norm_num)]
  simp

end
end Strauch
