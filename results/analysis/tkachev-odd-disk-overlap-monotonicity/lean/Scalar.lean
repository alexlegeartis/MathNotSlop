import BasicTrig
open Real Set
namespace TkScalar
noncomputable section
def H (t : ℝ) := π^2 * (sin t/t)^2
lemma pi2 : 49/5 < π^2 ∧ π^2 < 10 := by
  constructor <;> nlinarith [pi_gt_d2,pi_lt_d2]
lemma small {t : ℝ} (ht : 0 < t) (hu : t ≤ π/20) :
    0 < sin t ∧ t^2 < 1/40 ∧ 79/80 ≤ cos t := by
  have hs : t^2 < 1/40 := by nlinarith [pi2.2,pi_pos]
  exact ⟨sin_pos_of_pos_of_lt_pi ht (by linarith [pi_pos]),hs,
    by linarith [one_sub_sq_div_two_le_cos (x := t)]⟩
lemma bounds {t : ℝ} (ht : 0 < t) (hu : t ≤ π/20) :
    0 < (sin t)^2 ∧ (sin t)^2 < 1/40 ∧ 2798929/288000 ≤ H t ∧ H t < 10 := by
  obtain ⟨hp,hs,_⟩ := small ht hu
  have lo : 239/240 ≤ sin t/t := by
    rw [le_div_iff₀ ht]
    nlinarith [sin_ge_sub_cube ht.le,mul_lt_mul_of_pos_left hs ht]
  have hi : sin t/t ≤ 1 := (div_le_one ht).mpr (Real.sin_le ht.le)
  have sq : (239/240:ℝ)^2 ≤ (sin t/t)^2 := by nlinarith
  have top : (sin t/t)^2 ≤ 1 := by nlinarith
  refine ⟨sq_pos_of_pos hp,lt_of_le_of_lt Real.sin_sq_le_sq hs,?_,?_⟩
  · unfold H
    linarith [mul_le_mul pi2.1.le sq (sq_nonneg _) (sq_nonneg π)]
  · unfold H
    nlinarith [mul_le_mul_of_nonneg_left top (sq_nonneg π),pi2.2]
def slope (x : ℝ) := π^2 * (2 * (sin x / x) * ((cos x * x - sin x * 1) / x^2))
lemma dH (x : ℝ) (hx : 0 < x) : HasDerivAt H (slope x) x := by
  unfold H slope
  simpa only [Pi.pow_apply,Pi.div_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one] using!
    ((((hasDerivAt_sin x).div (hasDerivAt_id' x) hx.ne').pow 2).const_mul (π^2))
lemma slopes {x : ℝ} (hx : 0 < x) (h : x ≤ π/20) :
    slope x ≤ 0 ∧ 0 ≤ slope x + 800/237 * (2 * sin x * cos x) := by
  obtain ⟨hp,_,hc⟩ := small hx h
  obtain ⟨hn,he⟩ := gap hx h
  let w := 2 * sin x / x^3
  have hw : 0 < w := by unfold w; positivity
  have eq : slope x = -(w * (π^2 * (sin x - x*cos x))) := by
    unfold slope w
    field_simp
    <;> ring
  have cap : π^2 * (sin x-x*cos x) ≤ (800/237*cos x)*x^3 := by
    have a := mul_le_mul_of_nonneg_left he (sq_nonneg π)
    have b := mul_le_mul_of_nonneg_right (show π^2/3 ≤ 800/237*cos x by linarith [pi2.2])
      (show 0 ≤ x^3 by positivity)
    linarith
  have e : w * ((800/237*cos x)*x^3) = 800/237*(2*sin x*cos x) := by
    unfold w
    field_simp
    <;> ring
  rw [eq,← e]
  exact ⟨neg_nonpos.mpr (mul_nonneg hw.le (mul_nonneg (sq_nonneg _) hn)),
    by linarith only [mul_le_mul_of_nonneg_left cap hw.le]⟩
lemma compare {u t : ℝ} (hu : 0 < u) (hut : u < t) (ht : t ≤ π/20) :
    (sin u)^2 < (sin t)^2 ∧ H t ≤ H u ∧
      H u - H t ≤ 800/237*((sin t)^2-(sin u)^2) := by
  have hs := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos] : -(π/2) ≤ u)
    (by linarith [pi_pos] : t ≤ π/2) hut
  have h1 := increase hut.le (fun x => -H x) (by
    intro x hx
    have hp := hu.trans_le hx.1
    exact ⟨_,(dH x hp).neg,neg_nonneg.mpr (slopes hp (hx.2.trans ht)).1⟩)
  have h2 := increase hut.le (fun x => H x + 800/237*(sin x)^2) (by
    intro x hx
    have hp := hu.trans_le hx.1
    refine ⟨_,(dH x hp).add (((hasDerivAt_sin x).pow 2).const_mul (800/237)),?_⟩
    simpa using (slopes hp (hx.2.trans ht)).2)
  exact ⟨by nlinarith [(small hu (hut.le.trans ht)).1],neg_le_neg_iff.mp h1,by linarith⟩
end
end TkScalar
