import SineBounds
open Set
namespace Alexander

noncomputable def p : ℝ := Real.sqrt 2 / 2
noncomputable def c (k : ℝ) : ℝ := Real.sqrt (1-k^2)
noncomputable def capDiff (R k : ℝ) : ℝ :=
  8*Real.arcsin (p*R) - ((Real.pi+2*Real.arcsin k)*R + 2*Real.arcsin (c k*R))

theorem p_sq : p^2 = 1/2 := by
  unfold p
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem p_nonneg : 0 ≤ p := div_nonneg (Real.sqrt_nonneg _) (by norm_num)

theorem p_bounds : (707106:ℝ)/1000000 ≤ p ∧ p ≤ 1 := by
  constructor
  · apply (sq_le_sq₀ (by norm_num) p_nonneg).1
    rw [p_sq]
    norm_num
  · apply (sq_le_sq₀ p_nonneg (by norm_num)).1
    rw [p_sq]
    norm_num

theorem c_box (k lo hi : ℝ) (hk : k^2 ≤ 1) (hl : 0 ≤ lo) (hh : 0 ≤ hi)
    (h₁ : lo^2 ≤ 1-k^2) (h₂ : 1-k^2 ≤ hi^2) : lo ≤ c k ∧ c k ≤ hi := by
  have hc : 0 ≤ c k := Real.sqrt_nonneg _
  have hs : (c k)^2 = 1-k^2 := Real.sq_sqrt (sub_nonneg.2 hk)
  exact ⟨(sq_le_sq₀ hl hc).1 (hs ▸ h₁), (sq_le_sq₀ hc hh).1 (hs ▸ h₂)⟩

theorem arcsin_lower {a x : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 3/2)
    (hx : x ≤ 1) (hx' : 0 ≤ x) (h : Real.sin a ≤ x) : a ≤ Real.arcsin x := by
  exact (Real.le_arcsin_iff_sin_le ⟨by linarith [Real.pi_gt_d2],by linarith [Real.pi_gt_d2]⟩
     ⟨by linarith,hx⟩).2 h

theorem arcsin_upper {a x : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 3/2)
    (hx : x ≤ 1) (hx' : 0 ≤ x) (h : x ≤ Real.sin a) : Real.arcsin x ≤ a := by
  exact (Real.arcsin_le_iff_le_sin ⟨by linarith,hx⟩
     ⟨by linarith [Real.pi_gt_d2],by linarith [Real.pi_gt_d2]⟩).2 h

theorem cap_value_nineTenths : (1/100:ℝ) < capDiff (9/10) (2/5) := by
  have hc : c (2/5) ≤ (916516/1000000:ℝ) :=
    (c_box (2/5) 0 (916516/1000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  have ap : (6898/10000:ℝ) ≤ Real.arcsin (p*(9/10)) := by
    refine arcsin_lower (by norm_num) (by norm_num) ?_ (by exact mul_nonneg p_nonneg (by norm_num)) ?_
    · nlinarith only [p_bounds.2]
    · have h := sinUpper9 (x := (6898/10000:ℝ)) (by norm_num)
      linarith only [h,p_bounds.1]
  have ak : Real.arcsin (2/5:ℝ) ≤ (41152/100000:ℝ) := by
    refine arcsin_upper (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    have h := sinLower11 (x := (41152/100000:ℝ)) (by norm_num)
    linarith only [h]
  have ac : Real.arcsin (c (2/5)*(9/10)) ≤ (96997/100000:ℝ) := by
    refine arcsin_upper (by norm_num) (by norm_num) ?_ (by exact mul_nonneg (Real.sqrt_nonneg _) (by norm_num)) ?_
    · linarith only [hc]
    · have h := sinLower11 (x := (96997/100000:ℝ)) (by norm_num)
      linarith only [h,hc]
  unfold capDiff
  linarith only [ap,ak,ac,Real.pi_lt_d6]

theorem cap_value_ninetyNine : (1/20000:ℝ) < capDiff (99/100) (9/20) := by
  have hc : c (9/20) ≤ (893029/1000000:ℝ) :=
    (c_box (9/20) 0 (893029/1000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  have ap : (775445/1000000:ℝ) ≤ Real.arcsin (p*(99/100)) := by
    refine arcsin_lower (by norm_num) (by norm_num) ?_ (by exact mul_nonneg p_nonneg (by norm_num)) ?_
    · nlinarith only [p_bounds.2]
    · have h := sinUpper9 (x := (775445/1000000:ℝ)) (by norm_num)
      linarith only [h,p_bounds.1]
  have ak : Real.arcsin (9/20:ℝ) ≤ (466767/1000000:ℝ) := by
    refine arcsin_upper (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    have h := sinLower11 (x := (466767/1000000:ℝ)) (by norm_num)
    linarith only [h]
  have ac : Real.arcsin (c (9/20)*(99/100)) ≤ (1084563/1000000:ℝ) := by
    refine arcsin_upper (by norm_num) (by norm_num) ?_ (by exact mul_nonneg (Real.sqrt_nonneg _) (by norm_num)) ?_
    · linarith only [hc]
    · have h := sinLower11 (x := (1084563/1000000:ℝ)) (by norm_num)
      linarith only [h,hc]
  unfold capDiff
  linarith only [ap,ak,ac,Real.pi_lt_d6]

theorem cap_initial29 :
    0 < 8*p-(Real.pi+2*Real.arcsin (29/100)+2*c (29/100)) := by
  have hc : c (29/100) ≤ (9571:ℝ)/10000 :=
    (c_box (29/100) 0 (9571/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  have ha : Real.arcsin (29/100:ℝ) ≤ 295/1000 := by
    refine arcsin_upper (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    linarith only [sinLower3 (x := (295:ℝ)/1000) (by norm_num)]
  linarith only [hc,ha,Real.pi_lt_d2,p_bounds.1]

noncomputable def d : ℝ := Real.sin ((Real.pi+2*Real.arcsin (2/5))/8)

theorem d_box : 0 ≤ d ∧ d < 476/1000 := by
  have h₀ : 0 ≤ Real.arcsin (2/5:ℝ) := Real.arcsin_nonneg.2 (by norm_num)
  have ha : Real.arcsin (2/5:ℝ) ≤ 41152/100000 := by
    refine arcsin_upper (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    linarith only [sinLower11 (x := (41152:ℝ)/100000) (by norm_num)]
  have he : (Real.pi+2*Real.arcsin (2/5))/8 ≤ (496:ℝ)/1000 := by
    linarith [Real.pi_lt_d6]
  have hn : 0≤(Real.pi+2*Real.arcsin (2/5))/8 := by linarith [Real.pi_pos]
  have hhp : (496:ℝ)/1000 ≤ Real.pi/2 := by linarith [Real.pi_gt_d2]
  have hm := Real.strictMonoOn_sin.monotoneOn
    (show (Real.pi+2*Real.arcsin (2/5))/8 ∈ Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos], he.trans hhp⟩)
    (show (496:ℝ)/1000 ∈ Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos],hhp⟩) he
  refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi hn (by linarith [Real.pi_pos]), ?_⟩
  have hu := sinUpper5 (x := (496:ℝ)/1000) (by norm_num)
  unfold d
  linarith only [hu,hm]

theorem one_site_initial :
    0 < 8*p-2*c (2/5)-8*d := by
  have hc : c (2/5) ≤ (917:ℝ)/1000 :=
    (c_box (2/5) 0 (917/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  linarith only [hc,d_box.2,p_bounds.1]

theorem one_site_curvature :
    4*d^3*(p^2-d^2) < (c (2/5))^3*((c (2/5))^2-p^2) := by
  have hc : (916:ℝ)/1000 ≤ c (2/5) :=
    (c_box (2/5) (916/1000) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hc3 := pow_le_pow_left₀ (show (0:ℝ) ≤ 916/1000 by norm_num) hc 3
  have hc2 := pow_le_pow_left₀ (show (0:ℝ) ≤ 916/1000 by norm_num) hc 2
  have hd3 := pow_le_pow_left₀ d_box.1 d_box.2.le 3
  rw [p_sq]
  calc
    _ ≤ 4*((476:ℝ)/1000)^3*(1/2) := by
      have hh := mul_le_mul hd3 (show (1:ℝ)/2-d^2≤1/2 by nlinarith [sq_nonneg d])
        (by nlinarith [pow_le_pow_left₀ d_box.1 d_box.2.le 2])
        (by positivity)
      nlinarith
    _ < ((916:ℝ)/1000)^3 * (((916:ℝ)/1000)^2-1/2) := by norm_num
    _ ≤ _ := mul_le_mul hc3 (sub_le_sub_right hc2 _) (by norm_num) (by positivity)

#print axioms cap_value_ninetyNine
#print axioms one_site_curvature
end Alexander

