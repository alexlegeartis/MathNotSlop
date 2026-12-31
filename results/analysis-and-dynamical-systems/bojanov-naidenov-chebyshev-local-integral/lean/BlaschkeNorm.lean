import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Finset
open scoped BigOperators
namespace BN

noncomputable def S (m : Nat) (a : ℝ) (w : ℂ) : ℂ :=
    (a:ℂ) + (1-(a:ℂ)^2)*w*(∑ j ∈ Finset.range m, (-(a:ℂ)*w)^j)

theorem geom_factor (r : ℂ) (m : Nat) :
    (1-r)*(∑ j ∈ Finset.range m, r^j)=1-r^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,mul_add,ih,pow_succ]
    ring

theorem series_factor (m : Nat) (a : ℝ) (w : ℂ) :
    (1+(a:ℂ)*w)*S m a w =
      (a:ℂ)+w-(1-(a:ℂ)^2)*w*(-(a:ℂ)*w)^m := by
  have H := geom_factor (-(a:ℂ)*w) m
  have H' : (1+(a:ℂ)*w)*(∑ j ∈ Finset.range m, (-(a:ℂ)*w)^j)=1-(-(a:ℂ)*w)^m := by
    simpa [neg_mul,sub_neg_eq_add] using H
  unfold S
  rw [show (1+(a:ℂ)*w)*((a:ℂ)+(1-(a:ℂ)^2)*w*
      (∑ j ∈ Finset.range m, (-(a:ℂ)*w)^j)) =
      (1+(a:ℂ)*w)*(a:ℂ)+(1-(a:ℂ)^2)*w*
      ((1+(a:ℂ)*w)*(∑ j ∈ Finset.range m, (-(a:ℂ)*w)^j)) by ring,H']
  ring

theorem blaschke_equal_norm (a : ℝ) (w : ℂ) (hw : ‖w‖=1) :
    ‖(a:ℂ)+w‖ = ‖(1:ℂ)+(a:ℂ)*w‖ := by
  have H : w.re^2+w.im^2=1 := by
    have H' := Complex.sq_norm w
    rw [hw] at H'
    simpa [Complex.normSq_apply,pow_two,eq_comm] using H'
  have H2 : ‖(a:ℂ)+w‖^2=‖(1:ℂ)+(a:ℂ)*w‖^2 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,
      Complex.mul_re,Complex.mul_im,zero_mul,mul_zero,sub_zero,add_zero,zero_add]
    nlinarith [congrArg (fun x : ℝ => a^2*x) H]
  have hL : 0≤‖(a:ℂ)+w‖ := norm_nonneg _
  have hR : 0≤‖(1:ℂ)+(a:ℂ)*w‖ := norm_nonneg _
  rw [← abs_of_nonneg hL, ← abs_of_nonneg hR]
  exact (sq_eq_sq_iff_abs_eq_abs _ _).mp H2

theorem denominator_lower (a : ℝ) (w : ℂ) (ha : 0≤a) (hw : ‖w‖=1) :
    1-a ≤ ‖(1:ℂ)+(a:ℂ)*w‖ := by
  have H := norm_add_le ((1:ℂ)+(a:ℂ)*w) (-(a:ℂ)*w)
  have he : (1:ℂ)+(a:ℂ)*w+(-(a:ℂ)*w)=1 := by ring
  rw [he,norm_one,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,hw,mul_one] at H
  linarith

theorem series_norm_le (m : Nat) (a : ℝ) (w : ℂ)
    (ha : 0≤a) (ha1 : a<1) (hw : ‖w‖=1) :
    ‖S m a w‖ ≤ 1+(1+a)*a^m := by
  have hd := denominator_lower a w ha hw
  have hdpos : 0<‖(1:ℂ)+(a:ℂ)*w‖ := by linarith
  have heq := blaschke_equal_norm a w hw
  have hnon : 0≤1-a^2 := by nlinarith
  have hnorm :
      ‖(1-(a:ℂ)^2)*w*(-(a:ℂ)*w)^m‖=(1-a^2)*a^m := by
    rw [norm_mul,norm_mul,norm_pow,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,
      hw,mul_one,mul_one]
    rw [show (1-(a:ℂ)^2) = ((1-a^2:ℝ):ℂ) by push_cast; ring,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hnon]
  have H : ‖(1:ℂ)+(a:ℂ)*w‖*‖S m a w‖ ≤
      ‖(1:ℂ)+(a:ℂ)*w‖+(1-a^2)*a^m := by
    rw [← norm_mul,series_factor]
    calc
      _ ≤ ‖(a:ℂ)+w‖+‖(1-(a:ℂ)^2)*w*(-(a:ℂ)*w)^m‖ := norm_sub_le _ _
      _ = _ := by rw [heq,hnorm]
  have hm : 0≤(1+a)*a^m := mul_nonneg (by linarith) (pow_nonneg ha _)
  have H' := mul_le_mul_of_nonneg_right hd hm
  apply le_of_mul_le_mul_left _ hdpos
  calc
    _ ≤ ‖(1:ℂ)+(a:ℂ)*w‖+(1-a^2)*a^m := H
    _ = ‖(1:ℂ)+(a:ℂ)*w‖+(1-a)*((1+a)*a^m) := by ring
    _ ≤ ‖(1:ℂ)+(a:ℂ)*w‖+‖(1:ℂ)+(a:ℂ)*w‖*((1+a)*a^m) := add_le_add_right H' _
    _ = _ := by ring

#print axioms series_factor
#print axioms series_norm_le
end BN
