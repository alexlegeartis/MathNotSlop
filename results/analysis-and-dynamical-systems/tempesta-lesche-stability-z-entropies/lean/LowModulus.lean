import LowEstimate
namespace ZE
open Set Filter
open scoped BigOperators Topology

noncomputable def ratio (G:GroupLog) (s x:ℝ) : ℝ := h G (s*x)/h G x
noncomputable def ratioSet (G:GroupLog) (s:ℝ) : Set ℝ := {r|∃ x:ℝ,0<x ∧ ratio G s x=r}
noncomputable def R (G:GroupLog) (s:ℝ) : ℝ:=sSup (ratioSet G s)

lemma ratioSet_nonempty (G:GroupLog) (s:ℝ) : (ratioSet G s).Nonempty:=
  ⟨ratio G s 1,1,zero_lt_one,rfl⟩
lemma ratio_le_one (G:GroupLog) {s x:ℝ} (hs:0≤s) (hs1:s≤1) (hx:0<x) :
    ratio G s x≤1:=by
  unfold ratio
  apply (div_le_one (h_pos G hx)).mpr
  exact h_mono G (mul_nonneg hs hx.le) (by nlinarith)
lemma ratio_bdd (G:GroupLog) {s:ℝ} (hs:0≤s) (hs1:s≤1) : BddAbove (ratioSet G s):=by
  refine ⟨1,?_⟩
  rintro r ⟨x,hx,rfl⟩
  exact ratio_le_one G hs hs1 hx
lemma ratio_le_R (G:GroupLog) {s x:ℝ} (hs:0≤s) (hs1:s≤1) (hx:0<x) :
    ratio G s x≤R G s:=le_csSup (ratio_bdd G hs hs1) ⟨x,hx,rfl⟩
lemma R_le (G:GroupLog) {s B:ℝ} (H:∀ x:ℝ,0<x → ratio G s x≤B) : R G s≤B:=by
  apply csSup_le (ratioSet_nonempty G s)
  rintro z ⟨x,hx,rfl⟩
  exact H x hx
lemma s_le_ratio (G:GroupLog) {s x:ℝ} (hs:0≤s) (hs1:s≤1) (hx:0<x) :
    s≤ratio G s x:= (le_div_iff₀ (h_pos G hx)).mpr (h_scale_lower G hx.le hs hs1)

lemma low_omega_upper (G:GroupLog) {α t:ℝ} (ha0:0<α) (ha1:α<1) (ht:0≤t) (ht1:t≤1) :
    omega G α t≤gridConst α*R G (t^α):=by
  apply omega_le G ht
  intro W hW p q hq
  have H:=ratio_le_R G (Real.rpow_nonneg ht α) (Real.rpow_le_one ht ht1 ha0.le) (xW_pos hW ha1)
  exact (low_chg_upper G hW ha0 ha1 p q hq).trans
    (mul_le_mul_of_nonneg_left H (gridConst_pos ha1).le)

lemma spike_ratio_lower (G:GroupLog) {α t:ℝ} (ha0:0<α) (ha1:α<1) (ht:0<t)
    (htδ:t≤smallT α) (W:ℕ) (hW:2≤W) :
    ratio G (t^α) (xW α W)≤2*omega G α t:=by
  have E:W=(W-2)+1+1:=by omega
  obtain ⟨p,q,hpq,H⟩:=spike_low_bound G ha0 ha1 ht htδ (W-2)
  have hc:=chg_le_omega G ha0 ha1.ne (by omega : 2≤(W-2)+1+1) p q hpq
  have hx:=xW_pos (by omega : 2≤(W-2)+1+1) ha1
  have hS:=h_scale_lower G (show 0≤t^α*xW α ((W-2)+1+1) by positivity)
    (show (0:ℝ)≤1/2 by norm_num) (by norm_num : (1:ℝ)/2≤1)
  have H' :=H.trans hc
  have H'' :=div_le_div_of_nonneg_right hS (h_pos G hx).le
  rw [show (1/2)*(t^α*xW α ((W-2)+1+1))=t^α*xW α ((W-2)+1+1)/2 by ring] at H''
  rw [mul_div_assoc] at H''
  have J:=H''.trans H'
  unfold ratio
  rw [E]
  linarith

lemma ratio_grid_compare (G:GroupLog) {s x y K:ℝ} (hs:0≤s) (hx:0<x) (hxy:x≤y)
    (hyK:y≤K*x) (hK:1≤K) :
    ratio G s x≤K*ratio G s y:=by
  have hy:=hx.trans_le hxy
  have h1:=h_pos G hx
  have h2:=h_pos G hy
  have hnum:=h_mono G (mul_nonneg hs hx.le) (mul_le_mul_of_nonneg_left hxy hs)
  have hden: h G y≤K*h G x:=(h_mono G hy.le hyK).trans (h_scale_upper G hx.le hK)
  unfold ratio
  calc
    h G (s*x)/h G x≤h G (s*y)/h G x:=div_le_div_of_nonneg_right hnum h1.le
    _≤K*(h G (s*y)/h G y):=by
      rw [←mul_div_assoc]
      apply (div_le_div_iff₀ h1 h2).mpr
      calc
        h G (s*y)*h G y≤h G (s*y)*(K*h G x):=
          mul_le_mul_of_nonneg_left hden (h_nonneg G (mul_nonneg hs hy.le))
        _=K*h G (s*y)*h G x:=by ring

lemma ratio_small_x (G:GroupLog) {s x y C:ℝ} (hs:0≤s) (hx:0<x) (hy:0<y) (hxy:x≤y)
    (hC:∀ z:ℝ,0≤z → h G z≤C*z) :
    ratio G s x≤(C*y/h G y)*s:=by
  have H:=h_scale_lower G hy.le (div_nonneg hx.le hy.le) ((div_le_one hy).mpr hxy)
  rw [div_mul_cancel₀ _ hy.ne'] at H
  have hpos:=h_pos G hx
  have hypos:=h_pos G hy
  have H0:=hC (s*x) (mul_nonneg hs hx.le)
  unfold ratio
  calc
    h G (s*x)/h G x≤C*(s*x)/h G x:=div_le_div_of_nonneg_right H0 hpos.le
    _≤(C*y/h G y)*s:=by
      have hc:0≤C:=by
        have I:=hC 1 zero_le_one
        linarith [h_nonneg G zero_le_one]
      rw [div_mul_eq_mul_div]
      apply (div_le_div_iff₀ hpos hypos).mpr
      have H' := (div_le_iff₀ hy).mp (show h G y*x/y≤h G x by simpa [div_mul_eq_mul_div,mul_comm] using H)
      have I:=mul_le_mul_of_nonneg_left H' (mul_nonneg hc hs)
      convert I using 1 <;> ring

/-- Two-sided comparison with the complete continuous dilation modulus. -/
theorem low_modulus_comparison (G:GroupLog) {α:ℝ} (ha0:0<α) (ha1:α<1) :
    ∃ B:ℝ,0<B ∧ ∀ t:ℝ,0<t → t≤smallT α →
      R G (t^α)≤B*omega G α t ∧ omega G α t≤gridConst α*R G (t^α):=by
  obtain ⟨C,hC,hCP⟩:=h_upper_linear G
  let y:=xW α 2
  have hy:0<y:=xW_pos (by omega) ha1
  let K:=gridConst α
  have hK:1≤K:=by unfold K gridConst; linarith [div_pos (by norm_num : (0:ℝ)<1) (show 0<xW α 2 from hy)]
  let B:=max (2*K) (2*C*y/h G y)
  have hB:0<B:=(by linarith : 0<2*K).trans_le (le_max_left _ _)
  refine ⟨B,hB,?_⟩
  intro t ht htδ
  have ht1:=htδ.trans (smallT_le_one ha1)
  let s:=t^α
  have hs:0≤s:=Real.rpow_nonneg ht.le _
  have hs1:s≤1:=Real.rpow_le_one ht.le ht1 ha0.le
  have hω:0≤omega G α t:=by
    let p:=uniform 2 (by omega)
    exact (chg_nonneg G α p p).trans (chg_le_omega G ha0 ha1.ne (W:=2) le_rfl p p (by simpa [tv_self] using ht.le))
  constructor
  · apply R_le G
    intro x hx
    by_cases hxy:y≤x
    · obtain ⟨W,hW,hxW,hWx⟩:=grid_bracket ha0 ha1 hxy
      have I:=ratio_grid_compare G hs hx hxW hWx hK
      have J:=spike_ratio_lower G ha0 ha1 ht htδ W hW
      have HH:=I.trans (mul_le_mul_of_nonneg_left J (by linarith))
      have K2:K*(2*omega G α t)=2*K*omega G α t:=by ring
      rw [K2] at HH
      exact HH.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hω)
    · have I:=ratio_small_x G hs hx hy (le_of_not_ge hxy) hCP
      have J:=s_le_ratio G hs hs1 hy
      have J':=J.trans (spike_ratio_lower G ha0 ha1 ht htδ 2 le_rfl)
      have HH:=I.trans (mul_le_mul_of_nonneg_left J' (div_nonneg (mul_nonneg hC.le hy.le) (h_pos G hy).le))
      have E:(C*y/h G y)*(2*omega G α t)=(2*C*y/h G y)*omega G α t:=by ring
      rw [E] at HH
      exact HH.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hω)
  · exact low_omega_upper G ha0 ha1 ht.le ht1

end ZE
