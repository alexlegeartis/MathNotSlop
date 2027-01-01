import LocalRate
import SmallRate
import LogThreshold
import Tails
open Set Filter Topology MeasureTheory
namespace AK
noncomputable section
variable {d : ℕ} [MeasurableSpace (Config d)]
variable (μ : Measure (Config d)) [IsProbabilityMeasure μ]
/-- The probability cuts characterizing convergence in probability of the minimum
    average tour length to the finite number a (allowing +∞ when fewer than m atoms). -/
def TourLimit (side : ℕ→ℝ) (m : ℕ→ℕ) (a : ℝ) : Prop :=
  (∀ b<a, Tendsto (fun n => tourP μ (side n) (m n) b) atTop (𝓝 0)) ∧
  (∀ b>a, Tendsto (fun n => tourP μ (side n) (m n) b) atTop (𝓝 1))
def Vol (d : ℕ) (side : ℕ→ℝ) (n : ℕ) := (side n)^d
lemma vol_tendsto (hd : 1≤d) {side : ℕ→ℝ} (h : Tendsto side atTop atTop) : Tendsto (Vol d side) atTop atTop :=
  (tendsto_pow_atTop (α:=ℝ) (Nat.ne_zero_of_lt hd)).comp h
lemma m_real_tendsto {m : ℕ→ℕ} (hm : Tendsto m atTop atTop) :
  Tendsto (fun n => (m n:ℝ)) atTop atTop := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hm
lemma low_cut {K v g : ℝ} {J : ℝ→ℝ} (hPPP : PPPBasic μ) (hM : MomentData μ K v)
    (hd : 1≤d) (hV : VergesData μ g J) {side : ℕ→ℝ} {m : ℕ→ℕ}
    (hside : Tendsto side atTop atTop) (hm : Tendsto m atTop atTop) {t a b : ℝ}
    (ht : Tendsto (fun n => Real.log (Vol d side n)/(m n:ℝ)) atTop (𝓝 t))
    (hab : a<b) (hb : 0<b) (hs : t<rate J b) :
    Tendsto (fun n => tourP μ (side n) (m n) a) atTop (𝓝 0) := by
  obtain ⟨sigma,hts,hsi⟩ := exists_between hs
  have hmr := m_real_tendsto hm
  apply tail_upper (C:=(2:ℝ)^d) (s:=sigma) hmr (vol_tendsto hd hside) ht hts
  filter_upwards [hm.eventually (eventually_gt_atTop 0),hside.eventually (eventually_ge_atTop 1),
    hmr.eventually (eventually_ge_atTop (2*Real.sqrt d/(b-a))),
    hm.eventually (p_exp_upper μ hPPP hM hd hV hb hsi)] with n hmn hsn hbig hp
  have hb' : a*(m n:ℝ)+2*Real.sqrt d≤b*m n := by
    have H := (div_le_iff₀ (sub_pos.mpr hab)).mp hbig
    linarith
  refine ⟨tour_nonneg μ _ _ _,?_⟩
  exact (upper_grid μ hPPP hsn hmn hb').trans
    (mul_le_mul_of_nonneg_left hp (mul_nonneg (by positivity) (pow_nonneg (by linarith) _)))
lemma high_cut {K v g : ℝ} {J : ℝ→ℝ} (hPPP : PPPBasic μ) (hM : MomentData μ K v)
    (hd : 1≤d) (hV : VergesData μ g J) {side : ℕ→ℝ} {m : ℕ→ℕ}
    (hside : Tendsto side atTop atTop) (hm : Tendsto m atTop atTop) {t a : ℝ}
    (ht : ∀ᶠ n in atTop, t≤Real.log (Vol d side n)/(m n:ℝ))
    (ha : 0<a) (hs : rate J a<t) (hfit : ∀ᶠ n in atTop, 2*a*(m n:ℝ)≤side n) :
    Tendsto (fun n => tourP μ (side n) (m n) a) atTop (𝓝 1) := by
  obtain ⟨sigma,hIs,hst⟩ := exists_between hs
  apply tail_lower d (C:=(1/(3*a))^d) (s:=sigma) (m_real_tendsto hm) (vol_tendsto hd hside)
    (by positivity) hst ht
  filter_upwards [hm.eventually (eventually_gt_atTop 0),hfit,
    hm.eventually (p_exp_lower μ hPPP hM hd hV ha hIs)] with n hmn hf hp
  refine ⟨tour_le_one μ _ _ _,(lower_grid μ hPPP ha hmn hf).trans ?_⟩
  apply Real.exp_le_exp.mpr
  have hs : 0≤side n := (mul_nonneg (mul_nonneg (by norm_num) ha.le) (Nat.cast_nonneg _)).trans hf
  have h := mul_le_mul_of_nonneg_left hp (show 0≤(1/(3*a))^d*(side n)^d/(m n:ℝ)^d by positivity)
  unfold Vol
  linarith
lemma lift_high {side : ℕ→ℝ} {m : ℕ→ℕ} {a b : ℝ} (hab : a≤b)
    (h : Tendsto (fun n => tourP μ (side n) (m n) a) atTop (𝓝 1)) :
    Tendsto (fun n => tourP μ (side n) (m n) b) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun n => tour_mono μ (side n) (m n) hab) (fun n => tour_le_one μ _ _ _)
lemma rate_root {K v c g : ℝ} {J : ℝ→ℝ} (hPPP : PPPBasic μ) (hM : MomentData μ K v)
    (hd : 1≤d) (hA : AKOpen μ c) (hV : VergesData μ g J) {q : ℝ} (hq : 0<q) :
    ∃! a, a∈Ioo 0 c ∧ rate J a=1/q := by
  have ht := (small_rate hM.Kpos hM.vpos hd (fun a ha => rate_envelopes μ hPPP hM hd hV ha)).2
  exact (rateData μ hA hV).root ht (one_div_pos.mpr hq)
/-- The logarithmic window, stated using the inverse ratio log V/m. -/
theorem window_finite {K v c g : ℝ} {J : ℝ→ℝ} (hPPP : PPPBasic μ) (hM : MomentData μ K v)
    (hd : 1≤d) (hA : AKOpen μ c) (hV : VergesData μ g J) {side : ℕ→ℝ} {m : ℕ→ℕ}
    (hside : Tendsto side atTop atTop) (hm : Tendsto m atTop atTop) {q a : ℝ}
    (hq : 0<q) (ha : a∈Ioo 0 c) (hroot : rate J a=1/q)
    (ht : Tendsto (fun n => Real.log (Vol d side n)/(m n:ℝ)) atTop (𝓝 (1/q)))
    (hfit : ∀ b>0, ∀ᶠ n in atTop, 2*b*(m n:ℝ)≤side n) : TourLimit μ side m a := by
  have hR := rateData μ hA hV
  constructor
  · intro b hb
    obtain ⟨x,hbx,hxa⟩ := exists_between (show max b 0<a from max_lt hb ha.1)
    have hx : x∈Ioo 0 c := ⟨lt_of_le_of_lt (le_max_right _ _) hbx,hxa.trans ha.2⟩
    apply low_cut μ hPPP hM hd hV hside hm ht (lt_of_le_of_lt (le_max_left _ _) hbx) hx.1
    rw [← hroot]
    exact hR.anti hx ha hxa
  · intro b hb
    obtain ⟨x,hax,hxb⟩ := exists_between (show a<min b c from lt_min hb ha.2)
    have hx : x∈Ioo 0 c := ⟨ha.1.trans hax,lt_of_lt_of_le hxb (min_le_right _ _)⟩
    have hi : rate J x<1/q := by rw [← hroot]; exact hR.anti ha hx hax
    obtain ⟨t,hxt,htq⟩ := exists_between hi
    apply lift_high μ (lt_of_lt_of_le hxb (min_le_left _ _)).le
    exact high_cut μ hPPP hM hd hV hside hm (ht.eventually_const_lt htq |>.mono fun n hn => hn.le) hx.1 hxt (hfit x hx.1)
theorem window_zero {K v g : ℝ} {J : ℝ→ℝ} (hPPP : PPPBasic μ) (hM : MomentData μ K v)
    (hd : 1≤d) (hV : VergesData μ g J) {side : ℕ→ℝ} {m : ℕ→ℕ}
    (hside : Tendsto side atTop atTop) (hm : Tendsto m atTop atTop)
    (ht : Tendsto (fun n => Real.log (Vol d side n)/(m n:ℝ)) atTop atTop)
    (hfit : ∀ b>0, ∀ᶠ n in atTop, 2*b*(m n:ℝ)≤side n) : TourLimit μ side m 0 := by
  constructor
  · intro b hb
    apply tendsto_const_nhds.congr'
    filter_upwards [hm.eventually (eventually_gt_atTop 0)] with n hmn
    symm
    unfold tourP CEvent
    have he : {S : Config d | CycleOK (S∩Cube d (side n)) (m n) (b*m n)}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro S ⟨w,hw,hl⟩
      exact (not_le_of_gt (mul_neg_of_neg_of_pos hb (Nat.cast_pos.mpr hmn))) ((cycle_nonneg w).trans hl)
    rw [he,measureReal_empty]
  · intro b hb
    exact high_cut μ hPPP hM hd hV hside hm (ht.eventually (eventually_ge_atTop (rate J b+1))) hb
      (by linarith) (hfit b hb)
lemma window_infty_low {K v c g : ℝ} {J : ℝ→ℝ} (hPPP : PPPBasic μ) (hM : MomentData μ K v)
    (hd : 1≤d) (hA : AKOpen μ c) (hV : VergesData μ g J) {side : ℕ→ℝ} {m : ℕ→ℕ}
    (hside : Tendsto side atTop atTop) (hm : Tendsto m atTop atTop)
    (ht : Tendsto (fun n => Real.log (Vol d side n)/(m n:ℝ)) atTop (𝓝 0)) :
    ∀ a<c,Tendsto (fun n => tourP μ (side n) (m n) a) atTop (𝓝 0) := by
  intro a ha
  obtain ⟨b,hab,hbc⟩ := exists_between (show max a 0<c from max_lt ha hA.cpos)
  have hb : 0<b := lt_of_le_of_lt (le_max_right _ _) hab
  have hR := rateData μ hA hV
  exact low_cut μ hPPP hM hd hV hside hm ht (lt_of_le_of_lt (le_max_left _ _) hab) hb
    (mul_pos hb (hR.above _ (one_div_lt_one_div_of_lt hb hbc)))
end
end AK
