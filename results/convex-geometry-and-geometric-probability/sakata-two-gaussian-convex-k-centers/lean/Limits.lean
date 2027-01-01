import SmallBound
namespace Sakata
open Set Filter MeasureTheory Real Topology
noncomputable section

lemma invh_lim : Tendsto (fun k=>((h k)⁻¹)) atTop atTop := by
  simp_rw [h_inv]
  exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
lemma yRatio_lim {a:ℝ} (ha:0<a) : Tendsto (Ry · a) atTop (𝓝 1) := by
  unfold Ry
  apply mass_ratio δ (fun k=>h k*a/2) (Eventually.of_forall δ_pos) (Eventually.of_forall fun k=>by have := h_pos k; positivity)
  have h := invh_lim.const_mul_atTop (show 0<a/2 by positivity)
  convert h using 1
  funext k
  unfold δ
  field_simp [(h_pos k).ne'] <;> ring
lemma tRatio_lim {e:ℝ} (he:0<e) : Tendsto (Rt · e) atTop (𝓝 1) := by
  unfold Rt
  apply mass_ratio δ (fun _=>e) (Eventually.of_forall δ_pos) (Eventually.of_forall fun _=>he.le)
  have h := (invh_lim.atTop_mul_atTop₀ invh_lim).const_mul_atTop he
  convert h using 1
  funext k
  unfold δ
  field_simp [(h_pos k).ne'] <;> ring
lemma Gη_lim : Tendsto (fun k=>G (δ k) (η k)) atTop (𝓝 1) := by
  have H := (G_cont 1).continuousAt.tendsto.comp h_lim
  rw [show G 1 0=1 by simp [G]] at H
  apply H.congr'
  exact Eventually.of_forall fun k=>by
    change G 1 (h k) = G (δ k) (η k)
    rw [G_scale _ (δ_pos k)]
    congr 1
    unfold η δ
    field_simp [(h_pos k).ne'] <;> ring
lemma P_lim {a e:ℝ} (ha:0<a) (he:0<e) : Tendsto (fun k=>P k a e) atTop (𝓝 1) := by
  unfold P
  simpa using (Gη_lim.mul (yRatio_lim ha)).mul (tRatio_lim he)

lemma upper_eventual {ε:ℝ} (he:0<ε) : ∀ᶠ k in atTop, ∀ s∈I, S k s≤f s+ε := by
  have H : Tendsto (fun k=>2*δ k/(ε^2*mass 1)) atTop (𝓝 0) := by simpa using (δ_lim.const_mul 2).div_const (ε^2*mass 1)
  filter_upwards [H.eventually (eventually_lt_nhds (show (0:ℝ)<ε/2 by positivity))] with k hk s hs
  have hu:=S_upper k hs he
  have hb:=gauss_tail_bound (δ_pos k) he
  linarith

lemma lower_eventual {a b ε:ℝ} (ha:0<a) (hb:b<1) (he:0<ε) :
  ∀ᶠ k in atTop, ∀ s∈Icc a b, f s-ε≤S k s := by
  let e:=min ε (min (a/2) (1-b))
  have he0:0<e := lt_min he (lt_min (by positivity) (by linarith))
  have hea:e≤a/2 := (min_le_right _ _).trans (min_le_left _ _)
  have heb:e≤1-b := (min_le_right _ _).trans (min_le_right _ _)
  have heε:e≤ε := min_le_left _ _
  have H:=P_lim ha he0
  filter_upwards [H.eventually (eventually_gt_nhds (show 1-ε/2<1 by linarith))] with k hk s hs
  have hl:=S_lower k ha hb hs he0 hea heb
  have hf:=f_bounds (t:=s) ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hp:=P_bounds k a e
  have hh : f s-(e/4+(1-P k a e))≤(f s-e/4)*P k a e := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hf.2) (sub_nonneg.mpr hp.2),mul_nonneg he0.le (sub_nonneg.mpr hp.2)]
  linarith

lemma Lh_eventual (σ:ℝ) {ε:ℝ} (he:0<ε) :
  ∀ᶠ k in atTop, ∀ s:ℝ, |Lh σ k s-Llim σ s|≤ε := by
  have h1 := (G_cont σ).continuousAt.tendsto.comp h_lim
  have h2 := (G_cont σ).continuousAt.tendsto.comp η_lim
  have h0 : G σ 0=1 := by simp [G]
  rw [h0] at h1 h2
  have H:=h1.mul h2
  simp only [one_mul] at H
  filter_upwards [H.eventually (eventually_gt_nhds (show 1-ε<1 by linarith))] with k hk s
  change 1-ε < G σ (h k)*G σ (η k) at hk
  have hb:=Lh_squeeze σ k s
  have hl:=Llim_le_one (σ:=σ) (s:=s)
  have hln:=Llim_nonneg σ s
  have hP: G σ (h k)*G σ (η k)≤1 := (mul_le_mul (G_le _ _) (G_le _ _) (G_pos _ _).le zero_le_one).trans_eq (one_mul _)
  rw [abs_of_nonpos (sub_nonpos.mpr hb.2)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hP)]
end
end Sakata
