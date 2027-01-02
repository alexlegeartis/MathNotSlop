import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic
open Set MeasureTheory Real
namespace AV
noncomputable section
lemma chord268 {x : ℝ} (h : |x| ≤ π + 1/2) :
    |x| / 3 ≤ ‖1 - Complex.exp (Complex.I * x)‖ := by
  rw [norm_sub_rev,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]
  have pos (y : ℝ) (a : 0 ≤ y) (b : y ≤ 2) : y/3 ≤ sin y := by
    have h2 : y^2 ≤ 4 := by nlinarith
    nlinarith [Real.sin_ge_sub_cube a, mul_le_mul_of_nonneg_right h2 a]
  rcases le_total 0 x with g|g
  · rw [abs_of_nonneg g] at h ⊢
    linarith [le_abs_self (2*sin (x/2)),pos (x/2) (by linarith) (by linarith [pi_lt_d2])]
  · rw [abs_of_nonpos g] at h ⊢
    have p := pos (-(x/2)) (by linarith) (by linarith [pi_lt_d2])
    rw [sin_neg] at p
    linarith [neg_le_abs (2*sin (x/2))]
def den268 (w : ℂ) (s : ℝ) : ℂ := 1-(1-(s:ℂ))*w
def A (del eps : ℝ) (z : ℂ) := Complex.log (1-(1-(del:ℂ))*z) - Complex.log (1-(1-(eps:ℂ))*z)
lemma lower268 {w : ℂ} (hw : ‖w‖ ≤ 1) {s : ℝ} (hs : 0 < s) (h : s ≤ 1) :
    s ≤ (den268 w s).re ∧ ‖1-w‖ ≤ 2*‖den268 w s‖ := by
  have pr : s ≤ (den268 w s).re := by
    simp [den268,Complex.mul_re]
    nlinarith [Complex.re_le_norm w]
  have p := pr.trans (Complex.re_le_norm _)
  have e : 1-w = den268 w s - s*w := by unfold den268; ring
  refine ⟨pr,?_⟩
  rw [e]
  have g := norm_sub_le (den268 w s) ((s:ℂ)*w)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs] at g
  nlinarith
lemma radial268 {w : ℂ} (hw : ‖w‖ ≤ 1) {a b : ℝ} (ha : 0<a) (hab : a≤b) (hb : b≤1) :
    Complex.log (den268 w b) - Complex.log (den268 w a) =
      ∫ s in a..b, w / den268 w s := by
  have h (s : ℝ) (hs : s ∈ uIcc a b) : 0 < (den268 w s).re := by
    rw [uIcc_of_le hab] at hs
    exact (ha.trans_le hs.1).trans_le (lower268 hw (ha.trans_le hs.1) (hs.2.trans hb)).1
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro s hs
    have d : HasDerivAt (den268 w) w s := by
      have hd : HasDerivAt (fun z : ℂ => 1-(1-z)*w) w (s:ℂ) := by
        simpa using ((((hasDerivAt_id' (s:ℂ)).const_sub 1).mul_const w).const_sub 1)
      exact hd.comp_ofReal
    exact d.clog_real (Complex.mem_slitPlane_iff.mpr (Or.inl (h s hs)))
  · apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.div (by unfold den268; fun_prop) fun s hs =>
      ne_of_apply_ne Complex.re (by simpa using (h s hs).ne')
lemma radial_norm268 {w : ℂ} (hw : ‖w‖ ≤ 1) {a b : ℝ} (ha : 0<a) (hab : a≤b) (hb : b≤1) :
    ‖Complex.log (den268 w b) - Complex.log (den268 w a)‖ ≤ Real.log (b/a) := by
  rw [radial268 hw ha hab hb,← integral_one_div (a := a) (b := b)
    (by rw [uIcc_of_le hab]; exact fun h => ha.not_ge h.1)]
  apply intervalIntegral.norm_integral_le_of_norm_le hab
  · refine Filter.Eventually.of_forall ?_
    intro s hs
    rw [norm_div]
    have p := ha.trans hs.1
    exact div_le_div₀ zero_le_one hw p
      ((lower268 hw p (hs.2.trans hb)).1.trans (Complex.re_le_norm _))
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_const.div continuousOn_id (fun s hs => (ha.trans_le hs.1).ne')
lemma radial_tail268 {w : ℂ} (hw : ‖w‖ ≤ 1) {a b : ℝ} (ha : 0<a) (hab : a≤b) (hb : b≤1)
    (hn : 0 < ‖1-w‖) : ‖A b a w‖ ≤ (2/‖1-w‖)*b := by
  change ‖Complex.log (den268 w b) - Complex.log (den268 w a)‖ ≤ _
  rw [radial268 hw ha hab hb]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2/‖1-w‖) ?_).trans ?_
  · intro s hs
    rw [Set.uIoc_of_le hab] at hs
    have g := lower268 hw (ha.trans hs.1) (hs.2.trans hb)
    have dp : 0 < ‖den268 w s‖ := (ha.trans hs.1).trans_le (g.1.trans (Complex.re_le_norm _))
    rw [norm_div,div_le_div_iff₀ dp hn]
    exact (mul_le_of_le_one_left hn.le hw).trans g.2
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ ha.le) (by positivity)
end
end AV
