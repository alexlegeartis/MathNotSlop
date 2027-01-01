import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
open Set
namespace CW
theorem secondPoint (f p q : ℝ → ℝ) {h : ℝ} (hh : 0 < h)
    (hp : p 0 = 0)
    (df : ∀ x ∈ Icc 0 h, HasDerivAt f (p x) x)
    (dp : ∀ x ∈ Icc 0 h, HasDerivAt p (q x) x) :
    ∃ z ∈ Ioo 0 h, f h - f 0 = h^2 * q z / 2 := by
  obtain ⟨c,hc,ec⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f p hh
    (fun x hx => (df x hx).continuousAt.continuousWithinAt)
    (fun x hx => df x (Ioo_subset_Icc_self hx))
    (fun x => x*x) (fun x => x+x) (by fun_prop)
    (fun x _ => by
      have H := (hasDerivAt_id' x).mul (hasDerivAt_id' x)
      rw [one_mul,mul_one] at H
      exact H)
  obtain ⟨z,hz,ez⟩ := exists_hasDerivAt_eq_slope p q hc.1
    (fun x hx => (dp x ⟨hx.1,hx.2.trans hc.2.le⟩).continuousAt.continuousWithinAt)
    (fun x hx => dp x ⟨hx.1.le,(hx.2.trans hc.2).le⟩)
  rw [hp, sub_zero, sub_zero, eq_div_iff hc.1.ne'] at ez
  refine ⟨z, ⟨hz.1,hz.2.trans hc.2⟩, ?_⟩
  rw [← ez] at ec
  apply mul_right_cancel₀ hc.1.ne'
  linarith only [ec]

theorem offsetError {s h g ε : ℝ} (hs : 0 < s)
    (D L : ℝ → ℝ) (q : ℝ)
    (base : D 0 = 1 + h^2*q/2) (bq : |q+2*g| ≤ 2*ε)
    (der : ∀ x ∈ Icc 0 s, HasDerivAt D (L x) x)
    (bl : ∀ x ∈ Ioo 0 s, |L x - 4*g| ≤ ε) :
    |D s - (1 + g*(4*s-h^2))| ≤ ε*(h^2+s) := by
  obtain ⟨x,hx,ex⟩ := exists_hasDerivAt_eq_slope D L hs
    (fun x ht => (der x ht).continuousAt.continuousWithinAt)
    (fun x ht => der x (Ioo_subset_Icc_self ht))
  rw [sub_zero, eq_div_iff hs.ne', base] at ex
  obtain ⟨l,u⟩ := abs_le.mp (bl x hx)
  obtain ⟨a,b⟩ := abs_le.mp bq
  apply abs_le.mpr
  constructor
  · linarith only [ex, mul_le_mul_of_nonneg_right l hs.le, mul_le_mul_of_nonneg_right a (sq_nonneg h)]
  · linarith only [ex, mul_le_mul_of_nonneg_right u hs.le, mul_le_mul_of_nonneg_right b (sq_nonneg h)]
end CW
