module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! A sharp twisted Wirtinger inequality, including the two boundary angles ±π.
Only the values at the ends are related. The velocities need not match there. -/

noncomputable section
open MeasureTheory Set Real intervalIntegral
open Complex (I)
namespace Katz

def phase (a s : ℝ) : ℂ := Complex.exp (↑(a*s) * I)

@[simp] theorem phase_zero (a : ℝ) : phase a 0 = 1 := by simp [phase]

@[simp] theorem norm_phase (a s : ℝ) : ‖phase a s‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_deriv (a s : ℝ) :
    HasDerivAt (phase a) ((a : ℂ) * I * phase a s) s := by
  unfold phase
  simpa [mul_comm] using
    (((hasDerivAt_id' s).const_mul a).ofReal_comp.mul_const I).cexp

@[fun_prop] theorem phase_cont (a : ℝ) : Continuous (phase a) :=
  continuous_iff_continuousAt.mpr fun t ↦ (phase_deriv a t).continuousAt

private def coeff (a : ℝ) (z : ℝ → ℂ) (n : ℤ) :=
  fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1)
    (fun s ↦ phase (-a) s * z s) n

private theorem parseval (a : ℝ) {z : ℝ → ℂ} (hz : Continuous z) :
    HasSum (fun n ↦ ‖coeff a z n‖ ^ 2) (∫ s in (0 : ℝ)..1, ‖z s‖ ^ 2) := by
  have hc := (phase_cont (-a)).mul hz
  have hm : MemLp (fun s ↦ phase (-a) s * z s) 2 (volume.restrict (Ioc 0 1)) :=
    (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
      ((hc.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  simpa [coeff, norm_mul] using hasSum_sq_fourierCoeffOn zero_lt_one hm

private theorem coeff_integral (a : ℝ) (z : ℝ → ℂ) (n : ℤ) :
    coeff a z n = ∫ s in (0 : ℝ)..1, phase (-(2 * π * n + a)) s * z s := by
  rw [coeff, fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul]
  refine integral_congr fun s _ ↦ ?_
  rw [smul_eq_mul, ← mul_assoc, fourier_coe_apply, phase, phase, ← Complex.exp_add]
  push_cast
  congr 2
  ring

private theorem coeff_velocity {a : ℝ} {z v : ℝ → ℂ}
    (hd : ∀ s, HasDerivAt z (v s) s) (hv : Continuous v)
    (he : z 1 = phase a 1 * z 0) (n : ℤ) :
    coeff a v n = (↑(2 * π * n + a : ℝ) * I) * coeff a z n := by
  let b := 2 * π * n + a
  have hb : phase (-b) 1 * phase a 1 = 1 := by
    rw [phase, phase, ← Complex.exp_add]
    convert Complex.exp_int_mul_two_pi_mul_I (-n) using 2
    dsimp [b]
    push_cast
    ring
  have h := integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (fun s _ ↦ phase_deriv (-b) s) (fun s _ ↦ hd s)
    ((continuous_const.mul (phase_cont (-b))).intervalIntegrable _ _)
    (hv.intervalIntegrable _ _)
  rw [he, ← mul_assoc, hb, phase_zero, one_mul, sub_self] at h
  simp_rw [mul_assoc (↑(-b) * I : ℂ)] at h
  rw [intervalIntegral.integral_const_mul, Complex.ofReal_neg, neg_mul, neg_mul, zero_sub, neg_neg] at h
  rw [coeff_integral, coeff_integral]
  exact h

private theorem mode_bound {a : ℝ} (ha : |a| ≤ π) (n : ℤ) :
    a^2 ≤ (2 * π * n + a)^2 := by
  rcases lt_trichotomy n 0 with hn | hn | hn
  · have h : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have he : 2 * π * n + a ≤ -|a| := by
      nlinarith [le_abs_self a, mul_le_mul_of_nonneg_left h pi_pos.le]
    nlinarith [sq_abs a, abs_nonneg a]
  · simp [hn]
  · have h : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have he : |a| ≤ 2 * π * n + a := by
      nlinarith [neg_le_abs a, mul_le_mul_of_nonneg_left h pi_pos.le]
    nlinarith [sq_abs a, abs_nonneg a]

theorem twisted {a : ℝ} (ha : |a| ≤ π) {z v : ℝ → ℂ}
    (hd : ∀ s, HasDerivAt z (v s) s) (hv : Continuous v)
    (he : z 1 = phase a 1 * z 0) :
    a^2 * (∫ s in (0 : ℝ)..1, ‖z s‖ ^ 2) ≤ ∫ s in (0 : ℝ)..1, ‖v s‖ ^ 2 := by
  have hz : Continuous z := continuous_iff_continuousAt.mpr fun s ↦ (hd s).continuousAt
  refine hasSum_le (fun n ↦ ?_) ((parseval a hz).mul_left (a^2)) (parseval a hv)
  rw [coeff_velocity hd hv he, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one, mul_pow, sq_abs]
  exact mul_le_mul_of_nonneg_right (mode_bound ha n) (sq_nonneg _)

end Katz
