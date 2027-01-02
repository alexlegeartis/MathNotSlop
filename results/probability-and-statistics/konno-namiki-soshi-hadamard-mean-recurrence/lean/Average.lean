import Correlation
import Trig
import Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
open Filter Finset Matrix MeasureTheory Set Real Function
open scoped Classical ComplexConjugate BigOperators Matrix Interval
namespace KNS

def period : ℝ := 2*Real.pi

theorem period_pos : 0<period := by unfold period; positivity

theorem av_const (c : ℝ) : avR (fun _=>c)=c := by
  unfold avR; rw [intervalIntegral.integral_const]; simp [smul_eq_mul] <;> field_simp [Real.pi_ne_zero]

theorem av_add {f g : ℝ→ℝ} (hf : Continuous f) (hg : Continuous g) : avR (fun k=>f k+g k)=avR f+avR g := by
  unfold avR; rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]; ring

theorem av_sub {f g : ℝ→ℝ} (hf : Continuous f) (hg : Continuous g) : avR (fun k=>f k-g k)=avR f-avR g := by
  unfold avR; rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]; ring

theorem av_mul_const (f : ℝ→ℝ) (c : ℝ) : avR (fun k=>f k*c)=avR f*c := by
  unfold avR; rw [intervalIntegral.integral_mul_const]; ring

theorem av_const_mul (f : ℝ→ℝ) (c : ℝ) : avR (fun k=>c*f k)=c*avR f := by
  unfold avR; rw [intervalIntegral.integral_const_mul]; ring

theorem av_abs_le_one (f : ℝ→ℝ) (hf : Continuous f) (hb : ∀ k,|f k|≤1) : |avR f|≤1 := by
  unfold avR
  rw [abs_div,abs_of_pos (show (0:ℝ)<2*Real.pi from period_pos)]
  apply (div_le_one (show (0:ℝ)<2*Real.pi from period_pos)).2
  have h := intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (f:=f) (a:=0) (b:=2*Real.pi) (by linarith [Real.pi_pos])
  simp only [Real.norm_eq_abs] at h
  apply h.trans
  calc
    (∫ x in (0:ℝ)..2*Real.pi,|f x|)≤∫ x in (0:ℝ)..2*Real.pi,(1:ℝ) :=
      intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) (hf.abs.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) (fun x _=>hb x)
    _=2*Real.pi := by simp [intervalIntegral.integral_const]

theorem av_tsum_geom (f : ℕ→ℝ→ℝ) (hf : ∀ n, Continuous (f n)) (hb : ∀ n k,|f n k|≤1)
    (z : ℝ) (hz : 0≤z) (hz1 : z<1) :
    HasSum (fun n=>avR (f n)*z^n) (avR (fun k=>∑' n,f n k*z^n)) := by
  let ν := volume.restrict (Ioc (0:ℝ) (2*Real.pi))
  let F : ℕ→ℝ→ℝ := fun n k=>f n k*z^n
  have hp : (0:ℝ)≤2*Real.pi := period_pos.le
  haveI : IsFiniteMeasure ν := ⟨by unfold ν; rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hF (n : ℕ) : Integrable (F n) ν :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hp).1 (((hf n).mul continuous_const).intervalIntegrable _ _)
  have hb' (n : ℕ) : (∫ k,‖F n k‖ ∂ν)≤(2*Real.pi)*z^n := by
    have H := integral_mono (hF n).norm (integrable_const (z^n)) (fun k=>by
      simp only [F,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hz _)]
      exact mul_le_of_le_one_left (pow_nonneg hz _) (hb n k))
    simpa [ν,integral_const,Real.volume_real_Ioc_of_le hp] using H
  have hsum : Summable (fun n=>∫ k,‖F n k‖ ∂ν) :=
    ((summable_geometric_of_lt_one hz hz1).mul_left (2*Real.pi)).of_nonneg_of_le
      (fun _=>integral_nonneg (fun _=>norm_nonneg _)) hb'
  have H := (hasSum_integral_of_summable_integral_norm hF hsum).mul_right ((2*Real.pi)⁻¹)
  change HasSum (fun n=>(∫ k,F n k ∂ν)*(2*Real.pi)⁻¹) ((∫ k,∑' n,F n k ∂ν)*(2*Real.pi)⁻¹) at H
  unfold avR
  simp_rw [intervalIntegral.integral_of_le hp,div_eq_mul_inv]
  have he (n : ℕ) : (∫ k,F n k ∂ν)*(2*Real.pi)⁻¹=((∫ k in Ioc (0:ℝ) (2*Real.pi), f n k)*(2*Real.pi)⁻¹)*z^n := by
    unfold F ν; rw [integral_mul_const]; ring
  rw [←funext he]
  exact H

theorem reciprocal_double (a b : ℝ) (h : |b|<a) :
    avR (fun k=>1/(a+b*cos (2*k)))=1/Real.sqrt (a^2-b^2) := by
  let f := fun t : ℝ=>1/(a+b*cos t)
  have hp : Function.Periodic f (2*Real.pi) := by intro t; simp [f,Real.cos_add_two_pi]
  have hden (t : ℝ) : 0<a+b*cos t := by
    have H := mul_le_of_le_one_right (abs_nonneg b) (abs_cos_le_one t)
    rw [←abs_mul] at H
    linarith [neg_abs_le (b*cos t)]
  have hc : Continuous f := continuous_const.div (continuous_const.add (continuous_const.mul continuous_cos)) (fun _=>(hden _).ne')
  have H := intervalIntegral.integral_comp_mul_left (a:=0) (b:=2*Real.pi) f (by norm_num : (2:ℝ)≠0)
  change (∫ k in (0:ℝ)..2*Real.pi, f (2*k))=(2:ℝ)⁻¹ • ∫ k in 2*0..2*(2*Real.pi),f k at H
  have HH := hp.intervalIntegral_add_eq_add 0 (2*Real.pi) (fun u v=>hc.intervalIntegrable u v)
  rw [mul_zero,show (2:ℝ)*(2*Real.pi)=2*Real.pi+2*Real.pi by ring,HH,zero_add,smul_eq_mul] at H
  unfold avR
  change (∫ k in (0:ℝ)..2*Real.pi,f (2*k))/(2*Real.pi)=_
  rw [H]
  have K : (∫ k in (0:ℝ)..2*Real.pi,f k)=2*Real.pi/Real.sqrt (a^2-b^2) := ScalarWalk.reciprocal a b h
  rw [K]; field_simp [Real.pi_ne_zero]
  <;> ring

def qpoly (r z : ℝ) : ℝ := 1-2*(2*r^2-1)*z+z^2

def denom (r z k : ℝ) : ℝ := (1+z)^2-4*z*r^2*sin k^2

theorem denom_pos {r z : ℝ} (hr : 0≤r) (hr1 : r<1) (hz : 0≤z) (hz1 : z<1) (k : ℝ) : 0<denom r z k := by
  have hs : sin k^2≤1 := (sq_le_one_iff_abs_le_one _).2 (abs_sin_le_one _)
  have hrr : r^2≤1 := by nlinarith
  have hh : r^2*sin k^2≤1 := (mul_le_mul hrr hs (sq_nonneg _) zero_le_one).trans (by norm_num)
  unfold denom
  nlinarith [mul_le_mul_of_nonneg_left hh hz,sq_pos_of_pos (sub_pos.mpr hz1)]

theorem qpoly_pos {r z : ℝ} (hr : 0≤r) (hr1 : r<1) (hz : 0≤z) (hz1 : z<1) : 0<qpoly r z := by
  have H : denom r z (Real.pi/2)=qpoly r z := by unfold denom qpoly; rw [sin_pi_div_two]; ring
  rw [←H]; exact denom_pos hr hr1 hz hz1 _

theorem denom_average {r z : ℝ} (hr : 0≤r) (hr1 : r<1) (hz : 0≤z) (hz1 : z<1) :
    avR (fun k=>1/denom r z k)=1/((1+z)*Real.sqrt (qpoly r z)) := by
  let a := (1+z)^2-2*z*r^2
  let b := 2*z*r^2
  have hb : 0≤b := by dsimp [b]; positivity
  have hab : |b|<a := by
    rw [abs_of_nonneg hb]; dsimp [a,b]
    have hp := qpoly_pos hr hr1 hz hz1
    unfold qpoly at hp; linarith
  have he (k : ℝ) : denom r z k=a+b*cos (2*k) := by unfold denom a b; rw [cos_two_mul_eq_one_sub]; ring
  simp_rw [he]
  rw [reciprocal_double a b hab]
  have e : a^2-b^2=(1+z)^2*qpoly r z := by dsimp [a,b,qpoly]; ring
  rw [e,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by linarith : 0≤1+z)]

end KNS
