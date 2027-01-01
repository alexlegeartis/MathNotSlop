import GTransform
import Series
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

open MeasureTheory Set Filter
open scoped ENNReal Topology Convolution
namespace Strauch
noncomputable section

def powKer (n : ℕ) (x : ℝ) : ℝ := if 0 < x then x^n/n.factorial else 0
def smooth (n : ℕ) (x : ℝ) : ℝ := ∫ t : ℝ, H (n+1) t * powKer n (x-t)

theorem powKer_meas (n : ℕ) : Measurable (powKer n) := by
  unfold powKer
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

theorem LT_powKer (n : ℕ) (p : ℝ) (hp : 0 < p) : LT (powKer n) p = 1/p^(n+1) := by
  unfold LT
  have heq : (fun x => weight p x * powKer n x) =
      (Ioi 0).indicator (fun x => (x^n * Real.exp (-(p*x)))/n.factorial) := by
    funext x
    by_cases hx : 0 < x
    · simp [powKer,weight,hx,max_eq_left hx.le,neg_mul]
      ring
    · simp [powKer,hx]
  rw [heq,integral_indicator measurableSet_Ioi,integral_div]
  have hh := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n:ℝ)+1) (r:=p) (by positivity) hp
  rw [add_sub_cancel_right] at hh
  simp_rw [Real.rpow_natCast] at hh
  have hpow : (1 / p) ^ ((n:ℝ)+1) = (1/p)^(n+1 : ℕ) := by
    rw [← Real.rpow_natCast, Nat.cast_add,Nat.cast_one]
  rw [hh,hpow,Real.Gamma_nat_eq_factorial,div_pow,one_pow]
  field_simp [Nat.factorial_ne_zero]

theorem wPow_integrable (n : ℕ) (p : ℝ) (hp : 0 < p) :
    Integrable (fun x => weight p x * powKer n x) volume := by
  by_contra hn
  have heq := integral_undef hn
  change LT (powKer n) p = 0 at heq
  rw [LT_powKer n p hp] at heq
  exact (by positivity : 0 < 1 / p^(n+1)).ne' heq

theorem smooth_zero (n : ℕ) (x : ℝ) (hx : x ≤ 0) : smooth n x = 0 := by
  unfold smooth
  apply integral_eq_zero_of_ae
  filter_upwards with t
  by_cases ht : 0 < t
  · simp [powKer,show ¬ 0 < x-t by linarith]
  · simp [H_zero_nonpos (n+1) t (not_lt.mp ht)]

theorem smooth_formula (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    smooth n x = (1/(n.factorial:ℝ)) * ∫ t in 0..x, (x-t)^n * H (n+1) t := by
  have heq : (fun t => H (n+1) t * powKer n (x-t)) =
      (Ioo 0 x).indicator (fun t => (1/(n.factorial:ℝ)) * ((x-t)^n * H (n+1) t)) := by
    funext t
    by_cases ht : 0 < t
    · by_cases hxt : t < x
      · simp [powKer,ht,hxt,show 0 < x-t by linarith]
        ring
      · simp [powKer,ht,hxt,show ¬ 0 < x-t by linarith]
    · simp [ht,H_zero_nonpos (n+1) t (not_lt.mp ht)]
  rw [smooth,heq,integral_indicator measurableSet_Ioo,integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hx]

theorem wSmooth_eq (n : ℕ) (p x : ℝ) :
    weight p x * smooth n x =
      ((fun t => weight p t * H (n+1) t) ⋆ (fun u => weight p u * powKer n u)) x := by
  unfold smooth
  rw [← integral_const_mul,convolution_lsmul]
  apply integral_congr_ae
  filter_upwards with t
  change weight p x * (H (n+1) t * powKer n (x-t)) =
    (weight p t * H (n+1) t) * (weight p (x-t) * powKer n (x-t))
  by_cases ht : 0 < t
  · by_cases hxt : 0 < x-t
    · have hpos : 0 ≤ x := by linarith
      simp only [weight,max_eq_left ht.le,max_eq_left hxt.le,max_eq_left hpos]
      rw [show -p*x = -p*t + -p*(x-t) by ring,Real.exp_add]
      ring
    · simp [powKer,hxt]
  · simp [H_zero_nonpos (n+1) t (not_lt.mp ht)]

theorem LT_smooth_integrable (n : ℕ) (p : ℝ) (hp : 0 < p) :
    Integrable (fun x => weight p x * smooth n x) volume := by
  simp_rw [wSmooth_eq]
  exact (LT_integrable _ p hp.le (H_integrable n)).integrable_convolution
    (ContinuousLinearMap.lsmul ℝ ℝ) (wPow_integrable n p hp)

theorem LT_smooth (n : ℕ) (p : ℝ) (hp : 0 < p) :
    LT (smooth n) p = LT (H (n+1)) p / p^(n+1) := by
  unfold LT
  simp_rw [wSmooth_eq]
  rw [integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
    (LT_integrable _ p hp.le (H_integrable n)) (wPow_integrable n p hp)]
  change LT (H (n+1)) p * LT (powKer n) p = LT (H (n+1)) p / p^(n+1)
  rw [LT_powKer n p hp]
  ring

theorem smooth_cont (n : ℕ) : Continuous (smooth n) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hm : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun t => H (n+1) t * powKer n (y-t)) volume :=
    Eventually.of_forall fun y => ((H_meas (n+1)).mul ((powKer_meas n).comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable
  let c : ℝ := (|x|+1)^n/n.factorial
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hb : ∀ᶠ y in 𝓝 x, ∀ᵐ t : ℝ ∂volume,
      ‖H (n+1) t * powKer n (y-t)‖ ≤ c*‖H (n+1) t‖ := by
    filter_upwards [Iio_mem_nhds (show x<x+1 by linarith)] with y hy
    change y < x+1 at hy
    filter_upwards with t
    by_cases ht : 0 < t
    · by_cases hyt : 0 < y-t
      · rw [norm_mul,powKer,if_pos hyt,Real.norm_of_nonneg (div_nonneg (pow_nonneg hyt.le _) (Nat.cast_nonneg _))]
        have hh : y-t ≤ |x|+1 := by linarith [le_abs_self x]
        have hpow : (y-t)^n ≤ (|x|+1)^n := pow_le_pow_left₀ hyt.le hh _
        have hh' : (y-t)^n / (n.factorial:ℝ) ≤ c := div_le_div_of_nonneg_right hpow (by positivity)
        rw [mul_comm ‖H (n+1) t‖]
        exact mul_le_mul_of_nonneg_right hh' (norm_nonneg (H (n+1) t))
      · rw [powKer,if_neg hyt,mul_zero,norm_zero]; exact mul_nonneg hc (norm_nonneg _)
    · simp [H_zero_nonpos (n+1) t (not_lt.mp ht)]
  have hcont : ∀ᵐ t : ℝ ∂volume, ContinuousAt (fun y => H (n+1) t * powKer n (y-t)) x := by
    filter_upwards [volume.ae_ne x] with t ht
    rcases lt_or_gt_of_ne ht with h|h
    · have h' : (fun y => H (n+1) t * powKer n (y-t)) =ᶠ[𝓝 x]
          (fun y => H (n+1) t * ((y-t)^n/n.factorial)) := by
        filter_upwards [Ioi_mem_nhds h] with y hy
        change t < y at hy
        simp [powKer,show 0 < y-t by linarith]
      exact (show ContinuousAt (fun y => H (n+1) t * ((y-t)^n/n.factorial)) x by fun_prop).congr h'.symm
    · have h' : (fun y => H (n+1) t * powKer n (y-t)) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h] with y hy
        change y < t at hy
        simp [powKer,show ¬ 0 < y-t by linarith]
      exact continuousAt_const.congr h'.symm
  exact continuousAt_of_dominated hm hb ((H_integrable n).norm.const_mul c) hcont

/-- Lerch's classical uniqueness (1903, §II, p.347), in the continuous real
    special case. The exact general Lean theorem is already present in
    cslib-frontier's LaplaceTransform/Uniqueness.lean at 7c25159... .
    This separate established input assumes absolute integrability, equality
    of transforms, continuity, and no support outside the positive half-line. -/
def LaplaceUniqueness : Prop :=
  ∀ (f h : ℝ → ℝ), Continuous f → Continuous h →
    (∀ x ≤ 0, f x = 0) → (∀ x ≤ 0, h x = 0) →
    (∀ p > 0, Integrable (fun x => weight p x * f x) volume) →
    (∀ p > 0, Integrable (fun x => weight p x * h x) volume) →
    (∀ p > 0, LT f p = LT h p) → f = h

theorem g_smooth (P : DirichletIntegral) (U : LaplaceUniqueness) (n : ℕ) : g (n+1) = smooth n := by
  apply U _ _ (g_cont P _ (Nat.succ_pos n)) (smooth_cont n)
    (g_zero _) (smooth_zero n) (LT_g_integrable _) (LT_smooth_integrable n)
  intro p hp
  rw [LT_g _ p hp,LT_smooth n p hp]
  have h := transform_power n p hp
  rw [H1_eq_pdf] at h
  have h' : LT (H (n+1)) p = ((p * LT pdf p)^(n+1))/p := by
    apply (eq_div_iff hp.ne').2
    simpa [mul_comm] using h
  rw [h',mul_pow]
  field_simp [pow_ne_zero _ hp.ne']

end
end Strauch
