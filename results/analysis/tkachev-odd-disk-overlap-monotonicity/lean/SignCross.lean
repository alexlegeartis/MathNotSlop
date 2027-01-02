import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
open Set MeasureTheory
namespace TkScalar
lemma rise {l r : ℝ} {f g : ℝ → ℝ} (lr : l ≤ r) (cf : ContinuousOn f (Icc l r))
    (df : ∀ x ∈ Ioo l r, HasDerivAt f (g x) x) (hg : ∀ x ∈ Ioo l r, 0 ≤ g x) :
    f l ≤ f r := by
  have h : MonotoneOn f (Icc l r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc l r) cf
    · rw [interior_Icc]
      exact fun x hx => (df x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(df x hx).deriv]
      exact hg x hx
  exact h (left_mem_Icc.mpr lr) (right_mem_Icc.mpr lr) lr
lemma cross_nonneg {W D : ℝ → ℝ} {Y z : ℝ}
    (c : Continuous W) (h0 : W 0 = 0) (hY : 0 ≤ W Y)
    (der : ∀ s ∈ Ioo 0 Y, HasDerivAt W (D s) s)
    (sg : ∀ s ∈ Ioo 0 Y, (s ≤ z → 0 ≤ D s) ∧ (z ≤ s → D s ≤ 0)) :
    ∀ s ∈ Ioo 0 Y, 0 ≤ W s := by
  intro s hs
  rcases le_total s z with h|h
  · rw [← h0]
    exact rise (g := D) hs.1.le c.continuousOn
      (fun x hx => der x ⟨hx.1,hx.2.trans hs.2⟩)
      (fun x hx => (sg x ⟨hx.1,hx.2.trans hs.2⟩).1 (hx.2.le.trans h))
  · have hh := rise (f := fun x => -W x) (g := fun x => -D x) hs.2.le c.neg.continuousOn
      (fun x hx => (der x ⟨hs.1.trans hx.1,hx.2⟩).neg)
      (fun x hx => neg_nonneg.mpr ((sg x ⟨hs.1.trans hx.1,hx.2⟩).2 (h.trans hx.1.le)))
    exact hY.trans (neg_le_neg_iff.mp hh)
lemma contradiction {W D w R : ℝ → ℝ} {Y z k : ℝ} (hy : 0 < Y)
    (hz : z ∈ Ioo 0 Y) (hk : 0 < k)
    (c : Continuous W) (h0 : W 0 = 0) (hY : 0 ≤ W Y)
    (der : ∀ s ∈ Ioo 0 Y, HasDerivAt W (D s) s)
    (iD : IntervalIntegrable D volume 0 Y)
    (iw : IntervalIntegrable w volume 0 Y)
    (iw2 : IntervalIntegrable (fun s => s^2*w s) volume 0 Y)
    (sg : ∀ s ∈ Ioo 0 Y, D s = k * R s * (z^2*w s - s^2*w s))
    (pos : ∀ s ∈ Ioo 0 Y, 0 < R s ∧ 0 ≤ w s)
    (mono : (∀ s ∈ Ioo 0 Y, 0 ≤ W s) → MonotoneOn R (Ioo 0 Y))
    (mom : z^2 * (∫ s in (0:ℝ)..Y, w s) < ∫ s in (0:ℝ)..Y, s^2*w s) : False := by
  have sign (s : ℝ) (hs : s ∈ Ioo 0 Y) :
      (s ≤ z → 0 ≤ z^2*w s - s^2*w s) ∧ (z ≤ s → z^2*w s - s^2*w s ≤ 0) := by
    exact ⟨fun h => sub_nonneg.mpr (mul_le_mul_of_nonneg_right
      (by nlinarith [hs.1]) (pos s hs).2),
      fun h => sub_nonpos.mpr (mul_le_mul_of_nonneg_right
      (by nlinarith [hz.1]) (pos s hs).2)⟩
  have m := mono (cross_nonneg (z := z) c h0 hY der (by
    intro s hs
    rw [sg s hs]
    have h := (mul_pos hk (pos s hs).1).le
    exact ⟨fun e => mul_nonneg h ((sign s hs).1 e),
      fun e => mul_nonpos_of_nonneg_of_nonpos h ((sign s hs).2 e)⟩))
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hy.le iD
    (((iw.const_mul (z^2)).sub iw2).const_mul (k*R z)) (by
      intro s hs
      rw [sg s hs]
      rcases le_total s z with a|a
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (m hs hz a) hk.le)
          ((sign s hs).1 a)
      · exact mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left (m hz hs a) hk.le)
          ((sign s hs).2 a))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.le c.continuousOn der iD,h0,
    sub_zero,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (iw.const_mul _) iw2,
    intervalIntegral.integral_const_mul] at h
  exact (not_lt_of_ge (hY.trans h)) (mul_neg_of_pos_of_neg (mul_pos hk (pos z hz).1) (sub_neg.mpr mom))
end TkScalar
