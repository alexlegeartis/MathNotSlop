import PS.Bands
import Mathlib.Data.Real.Sqrt

/-! The last-band variation. Choose the new point of contact first. -/
noncomputable section
namespace PS
open Set

def branch (J x : ℝ) :=
  x/2 - 3/2 + Real.sqrt ((x/2 - 1/2)^2 + 3/2 + 4*J)

def twoBubble (a b J : ℝ) := piece a b b (branch J)

/-- The parameters of §10, with both cut positions doubled. -/
structure Candidate (a b J : ℝ) : Prop where
  ha : 0 ≤ a
  ab : a < b
  hb : b < 1
  contact : branch J b = b-a
  consistent : J = (∫ x in (0:ℝ)..1, twoBubble a b J x)/2

variable {a b c h J x y : ℝ} {u v : ℝ → ℝ}

lemma branch_bounds (hj : 0 ≤ J) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    (y-x)/4 ≤ branch J y - branch J x ∧ branch J y - branch J x ≤ (y-x)/2 := by
  let r (t : ℝ) := Real.sqrt ((t/2-1/2)^2+3/2+4*J)
  have he (t) : (r t)^2 = (t/2-1/2)^2+3/2+4*J := Real.sq_sqrt (by positivity)
  have hl (t) : 1 ≤ r t := by
    have hn : 0 ≤ r t := Real.sqrt_nonneg _
    nlinarith [he t, sq_nonneg (t/2-1/2)]
  have hr : r y ≤ r x := by
    nlinarith [he x,he y,hl x,hl y,
      mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 2-x-y by linarith)]
  have e : (r x-r y)*2 ≤ (y-x)/2 := calc
    _ ≤ (r x-r y)*(r x+r y) :=
      mul_le_mul_of_nonneg_left (by linarith [hl x,hl y]) (sub_nonneg.mpr hr)
    _ ≤ _ := by nlinarith [he x,he y,mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ x+y by linarith)]
  change (y-x)/4 ≤ (y/2-3/2+r y)-(x/2-3/2+r x) ∧
    (y/2-3/2+r y)-(x/2-3/2+r x) ≤ (y-x)/2
  constructor <;> linarith

lemma branch_slopes (hj : 0 ≤ J) (hx : 0 ≤ x) : Slopes (branch J) x 1 := by
  intro t y ht hty hy
  obtain ⟨l,r⟩ := branch_bounds hj (hx.trans ht) hty hy
  constructor <;> linarith

lemma Candidate.j_nonneg (s : Candidate a b J) : 0 ≤ J := by
  have e := s.contact
  have z := Real.sq_sqrt (show 0 ≤ (b/2-1/2)^2+3/2+4*J by
    by_contra! hn
    unfold branch at e
    rw [Real.sqrt_eq_zero_of_nonpos hn.le] at e
    linarith [s.hb,s.ab])
  unfold branch at e
  have he : Real.sqrt ((b/2-1/2)^2+3/2+4*J) = b-a-(b/2-3/2) := by linarith
  rw [he] at z
  by_contra! hj
  have hm (x : ℝ) (hx : b ≤ x) (_ : x ≤ 1) : 0 ≤ branch J x := by
    have h₂ : (3/2-x/2)^2 ≤ (x/2-1/2)^2+3/2+4*J := by
      nlinarith [sq_nonneg (b-a),
        mul_nonneg (sub_nonneg.mpr s.ab.le) (show 0 ≤ 3-b by linarith [s.hb])]
    have hl := Real.le_sqrt_of_sq_le h₂
    unfold branch
    linarith
  apply hj.not_ge
  rw [s.consistent]
  apply div_nonneg _ (by norm_num)
  apply intervalIntegral.integral_nonneg zero_le_one
  rintro t ⟨ht,ht'⟩
  unfold twoBubble piece
  split_ifs with h₁ h₂
  · exact le_rfl
  · linarith
  · exact hm t (le_of_not_ge h₂) ht'

lemma Candidate.bands (s : Candidate a b J) : Bands (twoBubble a b J) a b b :=
  piece_bands s.ha s.ab.le le_rfl s.hb.le _

lemma Candidate.profile (s : Candidate a b J) : Profile (twoBubble a b J) :=
  piece_profile s.ha s.ab.le le_rfl s.hb.le s.contact
    (branch_slopes s.j_nonneg s.bands.c0)

lemma Candidate.tail (s : Candidate a b J) (hx : b ≤ x) :
    twoBubble a b J x = branch J x := piece_tail s.ab.le le_rfl s.contact hx

private lemma split_int (u : ℝ → ℝ) (p : Profile u)
    (hb : 0 ≤ b) (bc : b ≤ c) (hc : c ≤ 1) :
    (∫ x in (0:ℝ)..1, u x) = (∫ x in (0:ℝ)..b, u x) + (∫ x in b..c, u x) +
      (∫ x in c..1, u x) ∧
    (∫ x in (0:ℝ)..1, energy u x) = (∫ x in (0:ℝ)..b, energy u x) +
      (∫ x in b..c, energy u x) + (∫ x in c..1, energy u x) := by
  constructor
  · rw [intervalIntegral.integral_add_adjacent_intervals (p.int le_rfl hb (bc.trans hc))
      (p.int hb bc hc), intervalIntegral.integral_add_adjacent_intervals
      (p.int le_rfl (hb.trans bc) hc) (p.int (hb.trans bc) hc le_rfl)]
  · rw [intervalIntegral.integral_add_adjacent_intervals (p.eint le_rfl hb (bc.trans hc))
      (p.eint hb bc hc), intervalIntegral.integral_add_adjacent_intervals
      (p.eint le_rfl (hb.trans bc) hc) (p.eint (hb.trans bc) hc le_rfl)]

private lemma mean_bounds (p : Profile u) :
    0 ≤ (∫ x in (0:ℝ)..1, u x) ∧ (∫ x in (0:ℝ)..1, u x) ≤ 1 := by
  refine ⟨intervalIntegral.integral_nonneg zero_le_one (fun _ h => (p.range h.1 h.2).1), ?_⟩
  calc
    _ ≤ ∫ _x in (0:ℝ)..1, (1:ℝ) := intervalIntegral.integral_mono_on zero_le_one
      (p.int le_rfl zero_le_one le_rfl) intervalIntegrable_const
      (fun _ h => (p.range h.1 h.2).2.trans h.2)
    _ = 1 := by simp

lemma Candidate.j_le (s : Candidate a b J) : J ≤ 1 := by
  rw [s.consistent]
  linarith [(mean_bounds s.profile).2]

lemma phi_loss (p : Profile u) (q : Profile v) (hb : 0 ≤ b) (bc : b ≤ c) (hc : c ≤ 1)
    (early : EqOn v u (Icc 0 b)) (late : EqOn v u (Icc c 1)) :
    phi u - 5*(c-b)^2 ≤ phi v := by
  have mid (t) (ht : t ∈ Icc b c) : |v t-u t| ≤ c-b := by
    obtain ⟨l,r⟩ := p.slopes hb ht.1 (ht.2.trans hc)
    obtain ⟨l',r'⟩ := q.slopes hb ht.1 (ht.2.trans hc)
    rw [abs_le]
    constructor <;> linarith [early (right_mem_Icc.mpr hb),ht.2]
  have hmid := energy_error (v := v) (d := c-b) p hb bc hc
    (q.slopes.cont.mono (Icc_subset_Icc hb hc)) (by
      intro t ht
      obtain ⟨e,g⟩ := q.range (hb.trans ht.1) (ht.2.trans hc)
      exact ⟨e,g.trans (ht.2.trans hc), mid t ht⟩)
  have heq {l r} (hl : l ≤ r) (e : EqOn v u (Icc l r)) :
      (∫ x in l..r, v x) = (∫ x in l..r, u x) ∧
      (∫ x in l..r, energy v x) = (∫ x in l..r, energy u x) := by
    rw [← uIcc_of_le hl] at e
    exact ⟨intervalIntegral.integral_congr e,
      intervalIntegral.integral_congr (fun x hx => congrArg (G x) (e hx))⟩
  obtain ⟨i₁,j₁⟩ := heq hb early
  obtain ⟨i₂,j₂⟩ := heq hc late
  have hi : |(∫ x in (0:ℝ)..1, v x) - ∫ x in (0:ℝ)..1, u x| ≤ (c-b)^2 := by
    rw [(split_int _ q hb bc hc).1, (split_int _ p hb bc hc).1, i₁,i₂, add_sub_add_right_eq_sub,
      add_sub_add_left_eq_sub, sq]
    exact int_error bc (q.int hb bc hc) (p.int hb bc hc) mid
  obtain ⟨ul,ur⟩ := mean_bounds p
  obtain ⟨vl,vr⟩ := mean_bounds q
  have hq := mul_le_mul (neg_le_neg (abs_le.mp hi).1) (add_le_add ur vr)
    (add_nonneg ul vl) (neg_nonneg.mpr (neg_nonpos.mpr (sq_nonneg _)))
  unfold phi
  rw [(split_int _ q hb bc hc).2,(split_int _ p hb bc hc).2,j₁,j₂]
  linarith only [hq,(abs_le.mp hmid).1,sq_nonneg (c-b)]

private lemma bonus_gain (ab : a < b) (bh : b < h) (l : (c-b)/4 ≤ h-b) :
    (b-a)^3*(c-b) ≤ bonus a h c - bonus a b b := by
  have l₁ : 0 < b-a := by linarith
  have l₂ : 0 < h-b := by linarith
  have e : 0 ≤ 6*(b-a)^2*(h-b)^2 + 4*(b-a)*(h-b)^3 + (h-b)^4 + (c-h)^4 := by
    positivity
  unfold bonus
  linarith only [e, mul_le_mul_of_nonneg_left l (pow_nonneg l₁.le 3)]

/-- Moving the contact point a distance d costs at most 5d² in
background rate. The box contribution gains at least r(b-a)³d/64. -/
theorem Candidate.gain (s : Candidate a b J) {r : ℝ} (hr : 0 < r) :
    ∃ h c, b < h ∧ h < c ∧ c < 1 ∧ Profile (piece a h c (branch J)) ∧
      phi (twoBubble a b J) + bonus a b b / 64*r <
        phi (piece a h c (branch J)) + bonus a h c / 64*r := by
  have hab : 0 < b-a := sub_pos.mpr s.ab
  obtain ⟨d,hd,h'⟩ := exists_between
    (lt_min (sub_pos.mpr s.hb) (show 0 < (b-a)^3*r/320 by positivity))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h'
  let c := b+d
  have bc : b < c := by unfold c; linarith
  have hc : c < 1 := by unfold c; linarith
  let h := a+branch J c
  obtain ⟨u,v⟩ := branch_bounds s.j_nonneg s.bands.c0 bc.le hc.le
  rw [s.contact] at u v
  have low : (c-b)/4 ≤ h-b := by unfold h; linarith
  have bh : b < h := by linarith
  have hl : h < c := by unfold h; linarith
  have eq : branch J c = h-a := by unfold h; ring
  have ah := s.ab.trans bh
  have hv := piece_bands s.ha ah.le hl.le hc.le (branch J)
  have q := piece_profile s.ha ah.le hl.le hc.le eq (branch_slopes s.j_nonneg hv.c0)
  refine ⟨h,c,bh,hl,hc,q,?_⟩
  have loss := phi_loss s.profile q s.bands.c0 bc.le hc.le (by
    rintro x ⟨hx,hx'⟩
    rcases le_total x a with l|l
    · rw [hv.first x ⟨hx,l⟩, s.bands.first x ⟨hx,l⟩]
    · rw [hv.second x ⟨l,hx'.trans bh.le⟩, s.bands.second x ⟨l,hx'⟩]) (by
    intro x hx
    rw [piece_tail ah.le hl.le eq hx.1, s.tail (bc.le.trans hx.1)])
  have gain := mul_le_mul_of_nonneg_right (bonus_gain s.ab bh low) hr.le
  have small : c-b < (b-a)^3*r/320 := by unfold c; linarith
  linarith only [loss,gain,mul_lt_mul_of_pos_right small (sub_pos.mpr bc)]

def proposed (a b J : ℝ) := rate (twoBubble a b J) (bonus a b b)

lemma rate_identity {w : ℝ} (u : ℝ → ℝ) (hw : w < 64) :
    phi u + w/64*rate u w = rate u w := by
  have hh : 1-w/64 ≠ 0 := by linarith
  have e : rate u w * (1-w/64) = phi u := div_mul_cancel₀ _ hh
  linarith

theorem Candidate.improve (s : Candidate a b J) (hp : 0 < proposed a b J) :
    ∃ h c, b < h ∧ h < c ∧ c < 1 ∧ Profile (piece a h c (branch J)) ∧
      proposed a b J < rate (piece a h c (branch J)) (bonus a h c) := by
  obtain ⟨h,c,bh,hl,hc,q,g⟩ := s.gain hp
  have hv := piece_bands s.ha (s.ab.trans bh).le hl.le hc.le (branch J)
  refine ⟨h,c,bh,hl,hc,q,?_⟩
  apply (lt_div_iff₀ (by linarith [hv.small] : 0 < 1-bonus a h c/64)).mpr
  unfold proposed at *
  rw [rate_identity _ s.bands.small] at g
  linarith

end PS
