import PS.Move
import PS.Rational

/-! Boundary points for a uniform comparison. At a vanishing second
band, extend the first band, then catch up by rising. -/
noncomputable section
namespace PS
open Set Sig

variable {a b J : ℝ}

lemma no_zero (he : branch J 0 = 0 - (0:ℝ))
    (hj : J = (∫ x in (0:ℝ)..1, twoBubble 0 0 J x)/2) : False := by
  have hz : 0 ≤ (0/2-1/2 : ℝ)^2+3/2+4*J := by
    by_contra! h
    unfold branch at he
    rw [Real.sqrt_eq_zero_of_nonpos h.le] at he
    norm_num at he
  have j : J = 1/8 := by
    have h := Real.sq_sqrt hz
    unfold branch at he
    nlinarith
  have h (x : ℝ) (hx : 0 ≤ x) : piece 0 0 0 (branch J) x = branch J x :=
    piece_tail le_rfl le_rfl he hx
  have hv := piece_profile (a := 0) (by norm_num) le_rfl le_rfl zero_le_one he
    (branch_slopes (by linarith) le_rfl)
  have hlt : (∫ x in (0:ℝ)..1, twoBubble 0 0 J x) < ∫ x in (0:ℝ)..1, x/2 := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one hv.slopes.cont (by fun_prop)
    · intro x hx
      rw [h x hx.1.le]
      linarith [(branch_bounds (J := J) (by linarith) le_rfl hx.1.le hx.2).2]
    · refine ⟨1,⟨zero_le_one,le_rfl⟩,?_⟩
      rw [h _ zero_le_one, j]
      unfold branch
      norm_num
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hi : (∫ x in (0:ℝ)..1, x/2) = (1:ℝ)^2/4-0^2/4 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => x^2/4)
    · intros; poly_deriv
    · apply Continuous.intervalIntegrable; fun_prop
  linarith

lemma full_tail_bound (ha : 0 ≤ a) (ha' : a ≤ 1) (he : branch J 1 = 1-a) (hj : 0 ≤ J) :
    proposed a 1 J < Rational.noteRate := by
  have p := piece_profile ha ha' le_rfl le_rfl he (branch_slopes hj zero_le_one)
  have hv := piece_bands ha ha' le_rfl le_rfl (branch J)
  obtain ⟨hi,hg⟩ := hv.integrals p (f := branch J) (fun _ h => piece_tail ha' le_rfl he h.1)
  have val : phi (twoBubble a 1 J) = 3/32*(a^4-4*a^2+4*a) := by
    unfold phi twoBubble
    rw [hi,hg]
    simp only [intervalIntegral.integral_same, initial, cost, area, start, flat, up]
    ring
  have poly : a^4-4*a^2+4*a ≤ 1094/1000 := by
    have hq : a^2+16*a/13-484/169 ≤ 0 := by nlinarith
    linarith only [mul_nonpos_of_nonpos_of_nonneg hq (sq_nonneg (a-8/13)),ha']
  have cut (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : x^4 ≤ x := by
    rw [show x^4=x^3*x by ring]
    simpa using mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hx' 3) hx
  have hbonus : bonus a 1 1 ≤ 1 := by
    simp only [bonus, sub_self, zero_pow (by decide : 4 ≠ 0), add_zero]
    linarith [cut a ha ha', cut (1-a) (by linarith) (by linarith)]
  apply (div_lt_iff₀ (by linarith : 0 < 1 - bonus a 1 1/64)).mpr
  rw [val]
  unfold Rational.noteRate
  linarith

theorem flat_gain (hb : 0 < b) (hb' : b < 1) (hj : 0 ≤ J)
    (he : branch J b = b-b) (hp : 0 < proposed b b J) :
    ∃ h c, b < h ∧ h < c ∧ c < 1 ∧ Profile (piece h c c (branch J)) ∧
      proposed b b J < rate (piece h c c (branch J)) (bonus h c c) := by
  obtain ⟨d,hd,h'⟩ := exists_between
    (lt_min (sub_pos.mpr hb') (show 0 < b^3*proposed b b J/320 by positivity))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h'
  let c := b+d
  have bc : b < c := by unfold c; linarith
  have hc : c < 1 := by unfold c; linarith
  let h := c-branch J c
  obtain ⟨u,v⟩ := branch_bounds hj hb.le bc.le hc.le
  rw [he] at u v
  have low : (c-b)/4 ≤ h-b := by unfold h; linarith
  have bh : b < h := by linarith
  have hl : h < c := by unfold h; linarith
  have eq : branch J c = c-h := by unfold h; ring
  have hh := hb.trans bh
  have hv := piece_bands hh.le hl.le le_rfl hc.le (branch J)
  have hu := piece_bands hb.le le_rfl le_rfl hb'.le (branch J)
  have p := piece_profile hb.le le_rfl le_rfl hb'.le he (branch_slopes hj hb.le)
  have q := piece_profile hh.le hl.le le_rfl hc.le eq (branch_slopes hj hv.c0)
  refine ⟨h,c,bh,hl,hc,q,?_⟩
  have loss := phi_loss p q hb.le bc.le hc.le (by
    intro x hx
    rw [hu.first x hx,hv.first x ⟨hx.1,hx.2.trans bh.le⟩]) (by
    intro x hx
    rw [piece_tail hl.le le_rfl eq hx.1,piece_tail le_rfl le_rfl he (bc.le.trans hx.1)])
  have gain : b^3*(c-b) ≤ bonus h c c - bonus b b b := by
    have l : 0 < h-b := by linarith
    have e : 0 ≤ 6*b^2*(h-b)^2+4*b*(h-b)^3+(h-b)^4+(c-h)^4 := by positivity
    unfold bonus
    linarith only [e,mul_le_mul_of_nonneg_left low (pow_nonneg hb.le 3)]
  have small : c-b < b^3*proposed b b J/320 := by unfold c; linarith
  have old : phi (piece b b b (branch J)) + bonus b b b / 64 * proposed b b J =
      proposed b b J := rate_identity _ hu.small
  apply (lt_div_iff₀ (by linarith [hv.small] : 0 < 1-bonus h c c/64)).mpr
  linarith only [old, loss, mul_le_mul_of_nonneg_right gain hp.le,
    mul_lt_mul_of_pos_right small (sub_pos.mpr bc)]

end PS
