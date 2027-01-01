import SupNorm
open Set Metric Filter Topology
open scoped ENNReal ContDiff
namespace BG
noncomputable section
variable (p : ℝ≥0∞) [Fact (1≤p)]

lemma coord_smooth (i : ℕ) (x : H) :
    ContDiffAt ℝ ∞ (fun w : H=>w i) x := (lp.evalCLM ℝ (fun _ : ℕ=>ℝ) 2 i).contDiff.contDiffAt
lemma M_smooth (hp : 0<p.toReal) (g : Gaps p.toReal) (i : ℕ) (x : H)
    (hx : x (i+1)≠0) : ContDiffAt ℝ ∞ (M p g i) x := by
  have he : M p g i = fun y : H => ((1-(tau g i)^p.toReal)* |y (i+1)|^p.toReal+
        ((y 0/10)^2+(tau g i*y (i+1))^2)^(p.toReal/2))^(1/p.toReal) := funext (M_formula p hp g i)
  rw [he]
  have ha := local_abs_smooth (coord_smooth (i+1) x) hx
  have h1 := (ha.rpow_const_of_ne (abs_ne_zero.mpr hx) : ContDiffAt ℝ ∞
      (fun y : H=> |y (i+1)|^p.toReal) x)
  have hc : ContDiffAt ℝ ∞ (fun y : H=>(y 0/10)^2+(tau g i*y (i+1))^2) x := by
    exact ((coord_smooth 0 x).div_const 10).pow 2 |>.add
      ((contDiffAt_const.mul (coord_smooth (i+1) x)).pow 2)
  have hcpos : 0<(x 0/10)^2+(tau g i*x (i+1))^2 := by
    have hh := sq_pos_of_ne_zero (mul_ne_zero (tau_pos g i).ne' hx)
    positivity
  have hc' := (hc.rpow_const_of_ne hcpos.ne' : ContDiffAt ℝ ∞
    (fun y : H=>((y 0/10)^2+(tau g i*y (i+1))^2)^(p.toReal/2)) x)
  have hsum : ContDiffAt ℝ ∞ (fun y : H=>(1-(tau g i)^p.toReal)* |y (i+1)|^p.toReal+
        ((y 0/10)^2+(tau g i*y (i+1))^2)^(p.toReal/2)) x :=
    (contDiffAt_const.mul h1).add hc'
  have ht := (Real.rpow_lt_rpow_iff (tau_pos g i).le (by norm_num) hp).2 (tau_small g i)
  rw [Real.one_rpow] at ht
  have hh : 0 < (1-(tau g i)^p.toReal)* |x (i+1)|^p.toReal+
        ((x 0/10)^2+(tau g i*x (i+1))^2)^(p.toReal/2) :=
    add_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos (abs_pos.mpr hx) _))
      (Real.rpow_pos_of_pos hcpos _)
  exact hsum.rpow_const_of_ne hh.ne'
lemma N_i_smooth (hp : 0<p.toReal) (D : MaxData) (g : Gaps p.toReal) (i : ℕ) (x : H) (hx : x≠0) :
    ContDiffAt ℝ ∞ (N_i p D g i) x := by
  by_cases hi : x (i+1)=0
  · have hlt : |x (i+1)| < (4/5:ℝ)*‖x‖ := by rw [hi,abs_zero]; positivity [norm_pos_iff.mpr hx]
    have hcont : Continuous fun y : H=> |y (i+1)| :=
      continuous_abs.comp (lp.evalCLM ℝ (fun _ : ℕ=>ℝ) 2 (i+1)).continuous
    have hev : ∀ᶠ y : H in 𝓝 x, |y (i+1)| < (4/5:ℝ)*‖y‖ :=
      hcont.continuousAt.eventually_lt ((continuous_const.mul continuous_norm).continuousAt) hlt
    have hs : ContDiffAt ℝ ∞ (fun y : H=>eu2 ‖y‖ ‖y‖) x := by
      unfold eu2
      have hh : ContDiffAt ℝ ∞ (fun y : H=>‖y‖^2+‖y‖^2) x :=
        ((contDiffAt_norm ℝ hx).pow 2).add ((contDiffAt_norm ℝ hx).pow 2)
      exact hh.sqrt (ne_of_gt (by positivity [norm_pos_iff.mpr hx]))
    exact hs.congr_of_eventuallyEq (hev.mono fun y hy=>N_inactive p hp D g i y hy.le)
  · have hs : ContDiffAt ℝ ∞ (fun y : H=>(‖y‖,M p g i y)) x :=
      (contDiffAt_norm ℝ hx).prodMk (M_smooth p hp g i x hi)
    have hne : (‖x‖,M p g i x)≠(0:ℝ×ℝ) := by
      intro he; exact (norm_ne_zero_iff.mpr hx) (congrArg Prod.fst he)
    change ContDiffAt ℝ ∞ ((fun w : ℝ×ℝ => outer D w.1 w.2) ∘ (fun y : H => (‖y‖,M p g i y))) x
    exact (outer_smooth D hne).comp x hs
theorem raw_smooth (hp : 0<p.toReal) (D : MaxData) (g : Gaps p.toReal) {x : H} (hx : x≠0) :
    ContDiffAt ℝ ∞ (rawNorm p D g) x := by
  obtain ⟨i,hi⟩ := raw_local p hp D g x hx
  apply (N_i_smooth p hp D g i x hx).congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds x (show 0<‖x‖/40 by positivity [norm_pos_iff.mpr hx])] with y hy
  exact hi y (by simpa [Metric.mem_ball,dist_eq_norm] using hy)

/-- Standard uniform smoothness of real Hilbert space, via parallelogram. -/
theorem hilbert_uniform_smooth : UniformSmooth H := by
  intro ε he
  refine ⟨ε,he,?_⟩
  intro u v hu hv t ht hte
  have h := parallelogram_law_with_norm ℝ u (t•v)
  rw [hu,norm_smul,Real.norm_of_nonneg ht.le,hv,mul_one] at h
  have hs : (‖u+t•v‖+‖u-t•v‖)^2≤4+4*t^2 := by
    nlinarith [sq_nonneg (‖u+t•v‖-‖u-t•v‖)]
  have hs' : ‖u+t•v‖+‖u-t•v‖≤2+t^2 := by
    by_contra! hbad
    have hh := pow_lt_pow_left₀ hbad (show 0≤2+t^2 by positivity) (by decide : (2:ℕ)≠0)
    nlinarith [sq_nonneg (t^2)]
  nlinarith [mul_le_mul_of_nonneg_right hte.le ht.le]

/-- Independently known uniformly smooth p-sum of finitely many Hilbert spaces,
    in particular ℝ ⊕_p ℓ₂². Mitani--Oshiro--Saito Thm6.4 and scalar ℓp smoothness. -/
def AuxiliaryLpSmoothInput : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1≤p)], 1<p.toReal → UniformSmooth (V p)

theorem raw_uniform_smooth (hp : 1<p.toReal) (D : MaxData) (g : Gaps p.toReal)
    (prior : AbsoluteSumInput) (aux : AuxiliaryLpSmoothInput) :
    SmoothFn (rawNorm p D g) := by
  have hp0 : 0<p.toReal := by linarith
  have smoothProduct := prior (fun z=>outer D z.1 z.2) (outer_norm D) (outer_abs D)
    (fun z hz=>(outer_smooth D hz).of_le (by norm_num)) H (V p)
    hilbert_uniform_smooth (aux p hp)
  intro ε he
  obtain ⟨δ,hδ,hs⟩ := smoothProduct ε he
  refine ⟨min δ (1/200),lt_min hδ (by norm_num),?_⟩
  intro x y hx hy
  have hxne : x≠0 := by
    intro heq
    have h := (raw_isNorm p hp0 D g).2.1 x
    have hh := h.2 heq
    linarith
  have hxlow : (1/4:ℝ)≤‖x‖ := by linarith [(raw_bounds p hp0 D g x).2]
  have hySmall : ‖y‖<‖x‖/40 := by
    have h := (raw_bounds p hp0 D g y).1
    linarith [hy.trans_le (min_le_right δ (1/200))]
  obtain ⟨i,hi⟩ := raw_local p hp0 D g x hxne
  have hxi : rawNorm p D g x=N_i p D g i x := hi x (by rw [sub_self,norm_zero]; positivity [norm_pos_iff.mpr hxne])
  have hplus : rawNorm p D g (x+y)=N_i p D g i (x+y) := hi _ (by simpa using hySmall)
  have hminus : rawNorm p D g (x-y)=N_i p D g i (x-y) := hi _ (by
    rw [show x-y-x=-y by abel,norm_neg]; exact hySmall)
  have hyi : N_i p D g i y<δ := (N_le_raw p hp0 D g i y).trans_lt (hy.trans_le (min_le_left _ _))
  have HH := hs (x,L p g i x) (y,L p g i y) (show N_i p D g i x=1 from hxi.symm.trans hx) hyi
  change outer D ‖x+y‖ ‖L p g i x+L p g i y‖+outer D ‖x-y‖ ‖L p g i x-L p g i y‖-2≤
    ε*outer D ‖y‖ ‖L p g i y‖ at HH
  rw [←map_add,←map_sub] at HH
  change N_i p D g i (x+y)+N_i p D g i (x-y)-2≤ε*N_i p D g i y at HH
  rw [hplus,hminus]
  exact HH.trans (mul_le_mul_of_nonneg_left (N_le_raw p hp0 D g i y) he.le)

end
end BG
