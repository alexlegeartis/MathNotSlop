import Asymptotic
open scoped ContDiff
open Set Filter Topology
namespace GammaRatio
noncomputable section

lemma psi_shift_limit (gp:GammaTheory) {b:ℝ} (hb:0<b) :
    Tendsto (fun x:ℝ=>psi (x+b)) (𝓝[>]0) (𝓝 (psi b)) := by
  have hc : ContinuousAt psi b := (psi_cont gp b hb).continuousAt (Ioi_mem_nhds hb)
  have hs : Tendsto (fun x:ℝ=>x+b) (𝓝[>]0) (𝓝 b) := by
    have ht := (tendsto_id.add (tendsto_const_nhds (x:=b)) : Tendsto (fun x:ℝ=>x+b) (𝓝 0) (𝓝 (0+b)))
    simpa using ht.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
  exact hc.tendsto.comp hs

lemma omega_scaled_limit (gp:GammaTheory) {h:ℝ} (hh:0<h) :
    Tendsto (fun x:ℝ=>x*omega h x) (𝓝[>]0) (𝓝 (1/h)) := by
  have hdiff := (psi_shift_limit gp hh).sub (psi_shift_limit gp (b:=1) zero_lt_one)
  have hxs := (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)).mul hdiff
  have hlim := (hxs.add (tendsto_const_nhds (x:=(1:ℝ)))).div_const h
  simp only [zero_mul,zero_add] at hlim
  apply hlim.congr'
  filter_upwards [show ∀ᶠ x:ℝ in 𝓝[>]0,0<x from self_mem_nhdsWithin] with x hx
  change (x*(psi (x+h)-psi (x+1))+1)/h=x*omega h x
  rw [omega,gp.psi_rec x hx]
  field_simp [hx.ne',hh.ne']
  ring

lemma Q_div_limit_small (gp:GammaTheory) {h:ℝ} (hh:0<h) (hh':h<1) :
    Tendsto (fun x:ℝ=>Q h x/x) (𝓝[>]0) (𝓝 h) := by
  have hi := (omega_scaled_limit gp hh).inv₀ (one_div_ne_zero hh.ne')
  rw [inv_div,div_one] at hi
  have hg := R_div_zero hh (show 1<1/h from (lt_div_iff₀ hh).2 (by simpa using hh'))
  change Tendsto (fun x:ℝ=>G h x/x) _ _ at hg
  have hlim := hi.sub hg
  rw [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards with x
  change (x*omega h x)⁻¹-G h x/x=Q h x/x
  rw [Q,sub_div,one_div]
  rw [mul_inv]
  simp [div_eq_mul_inv,mul_comm]

lemma Q_limit_small (gp:GammaTheory) {h:ℝ} (hh:0<h) (hh':h<1) :
    Tendsto (Q h) (𝓝[>]0) (𝓝 0) := by
  have hlim := (Q_div_limit_small gp hh hh').mul
    (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0))
  rw [mul_zero] at hlim
  apply hlim.congr'
  filter_upwards [show ∀ᶠ x:ℝ in 𝓝[>]0,0<x from self_mem_nhdsWithin] with x hx
  exact div_mul_cancel₀ _ hx.ne'

lemma antitone_pos_at_not_zero {f:ℝ→ℝ} (hanti:AntitoneOn f (Ioi 0)) {y:ℝ}
    (hy:0<y) (hpos:0<f y) (hl:Tendsto f (𝓝[>]0) (𝓝 0)) : False := by
  have hev : ∀ᶠ x:ℝ in 𝓝[>]0, f y≤f x := by
    filter_upwards [show ∀ᶠ x:ℝ in 𝓝[>]0,0<x from self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hy)] with x hx hx'
    exact hanti hx hy (le_of_lt hx')
  have hh := le_of_tendsto_of_tendsto tendsto_const_nhds hl hev
  linarith
lemma Q_not_cm_small (gp:GammaTheory) {h:ℝ} (hh:0<h) (hh':h<1) : ¬CM (Q h) := by
  intro hc
  have hev := (Q_div_limit_small gp hh hh').eventually (Ioi_mem_nhds hh)
  have hpos : ∀ᶠ x:ℝ in 𝓝[>]0, 0<x := self_mem_nhdsWithin
  obtain ⟨y,hy,hQ⟩ := (hpos.and hev).exists
  exact antitone_pos_at_not_zero (cm_antitone hc) hy ((div_pos_iff_of_pos_right hy).1 hQ) (Q_limit_small gp hh hh')
lemma Q_negative_large (gp:GammaTheory) {h x:ℝ} (hh:1<h) (hx:0<x) : Q h x<0 := by
  have hh0 : 0<h := by linarith
  have hg := G_pos hh0 hx
  have hp := gp.P_gt_one h x hh hx
  have hp' :0<P h x := by linarith
  have hpform := P_formula gp hh0 hx
  have hw : 0<omega h x := by
    have hpw : 0<G h x*omega h x:=hpform ▸ hp'
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hg.le hn)) hpw
  have he : Q h x=G h x*(1/P h x-1) := by
    rw [Q,hpform]
    field_simp [hw.ne',hg.ne']
  rw [he]
  exact mul_neg_of_pos_of_neg hg (sub_neg.mpr ((div_lt_iff₀ hp').2 (by simpa using hp)))
lemma P_one {x:ℝ} (hx:0<x) : P 1 x=1 := by
  unfold P
  have he : G 1=ᶠ[𝓝 x] id := by filter_upwards [Ioi_mem_nhds hx] with y hy; exact G_one hy
  rw [he.deriv_eq]
  exact (hasDerivAt_id x).deriv
lemma Q_one (gp:GammaTheory) {x:ℝ} (hx:0<x) : Q 1 x=0 := by
  have he := P_formula gp zero_lt_one hx
  rw [P_one hx,G_one hx] at he
  have hw : omega 1 x=1/x := by apply (eq_div_iff hx.ne').2; linarith
  rw [Q,hw,G_one hx]
  field_simp [hx.ne']
  ring

lemma P_cm_iff (p:LogGammaPrior) (lp:LaplaceTheory) (ct:ClassesTheory) (gp:GammaTheory)
    (cv:KernelLogConvex) {h:ℝ} (hh:0<h) : CM (P h)↔1≤h := by
  constructor
  · intro hm
    have ht : BF (G h) := ⟨fun x hx=>(G_pos hh hx).le,R_smooth gp hh _,hm⟩
    have hb := (bf_necessary ct gp hh (one_div_pos.mpr hh) ht).1
    have he := (div_le_iff₀ hh).1 hb
    simpa using he
  · intro h1
    have hb := bf_sufficient p lp ct gp cv hh (one_div_pos.mpr hh) ((div_le_iff₀ hh).2 (by simpa using h1))
      (by field_simp <;> norm_num)
    exact hb.2.2
lemma Q_cm_iff (gp:GammaTheory) {h:ℝ} (hh:0<h) : CM (Q h)↔h=1 := by
  constructor
  · intro hc
    rcases lt_trichotomy h 1 with hl|he|hg
    · exact False.elim (Q_not_cm_small gp hh hl hc)
    · exact he
    · exact False.elim ((not_lt_of_ge (cm_nonneg hc zero_lt_one)) (Q_negative_large gp hg zero_lt_one))
  · intro he
    subst h
    exact cm_congr (cm_const (show (0:ℝ)≤0 from le_rfl)) (fun x hx=>Q_one gp hx)

lemma diag_div_zero (gp:GammaTheory) : Tendsto (fun x:ℝ=>diagonal x/x) (𝓝[>]0) (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) 1 zero_lt_one).comp
    (tendsto_inv_nhdsGT_zero : Tendsto (fun x:ℝ=>x⁻¹) (𝓝[>]0) atTop)
  have hdecay : Tendsto (fun x:ℝ=>Real.exp (-1/x)/x) (𝓝[>]0) (𝓝 0) := by
    simpa [Function.comp_def,Real.rpow_one,one_mul,div_eq_mul_inv,mul_comm] using ht
  have he := Real.continuous_exp.continuousAt.tendsto.comp (psi_shift_limit gp (b:=1) zero_lt_one)
  have hlim := he.mul hdecay
  rw [mul_zero] at hlim
  apply hlim.congr'
  filter_upwards [show ∀ᶠ x:ℝ in 𝓝[>]0,0<x from self_mem_nhdsWithin] with x hx
  change Real.exp (psi (x+1))*(Real.exp (-1/x)/x)=diagonal x/x
  rw [diagonal,gp.psi_rec x hx]
  rw [← mul_div_assoc,← Real.exp_add]
  congr 2
  ring
lemma diagonal_not_bernstein (ct:ClassesTheory) (gp:GammaTheory) : ¬BF diagonal := by
  intro hf
  apply antitone_positive_not_zero (ct.bf_ratio_anti _ hf) _ (diag_div_zero gp)
  simpa [diagonal] using Real.exp_pos (psi 1)

end
end GammaRatio
