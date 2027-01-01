import HighEndpoint
namespace ZE
open Set Filter
open scoped BigOperators Topology

lemma high_chg_eq (G:GroupLog) {α:ℝ} (ha:1<α) {W:ℕ} (p q:Prob W) :
    chg G α p q=|F G α (lp α p)-F G α (lp α q)|/|G.L (uniformPower α W)|:=by
  have ha0:0<α:=by linarith
  unfold chg F
  rw [if_pos (lp_pos ha0 p),if_pos (lp_pos ha0 q),lp_pow ha0 p,lp_pow ha0 q]

lemma uniformPower_anti {α:ℝ} (ha:1<α) {W:ℕ} (hW:2≤W) :
    uniformPower α W≤uniformPower α 2:=by
  have hn:0<(W:ℝ):=by positivity
  unfold uniformPower
  change (W:ℝ)^(1-α)≤(2:ℝ)^(1-α)
  rw [show 1-α= -(α-1) by ring,Real.rpow_neg hn.le,Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _)
    (Real.rpow_le_rpow (by norm_num : (0:ℝ)≤2) (by exact_mod_cast hW) (by linarith))

lemma high_den_lower (G:GroupLog) {α:ℝ} (ha:1<α) {W:ℕ} (hW:2≤W) :
    0 < |G.L (uniformPower α 2)| ∧ |G.L (uniformPower α 2)|≤|G.L (uniformPower α W)|:=by
  have H:=uniformPower_high hW ha
  have H2:=uniformPower_high (by omega : 2≤2) ha
  have L:=G.strictMono_pos.monotoneOn H.1 H2.1 (uniformPower_anti ha hW)
  rw [abs_of_neg (L_neg H.1 H.2),abs_of_neg (L_neg H2.1 H2.2)]
  exact ⟨by linarith [L_neg (G:=G) H2.1 H2.2],by linarith⟩

lemma high_chg_upper (G:GroupLog) (B:FiniteEndpoint G) {α t:ℝ} (ha:1<α) {W:ℕ} (hW:2≤W)
    (p q:Prob W) (ht:tv p q≤t) :
    chg G α p q≤Fmod G α t/|G.L (uniformPower α 2)|:=by
  have ha0:0<α:=by linarith
  have hW0:0<W:=by omega
  have H:=Fdiff_le_mod G B ha0
    (show lp α p∈Icc 0 1 from ⟨(lp_pos ha0 p).le,lp_le_one hW0 ha p⟩)
    (show lp α q∈Icc 0 1 from ⟨(lp_pos ha0 q).le,lp_le_one hW0 ha q⟩)
    ((lp_diff ha p q).trans ht)
  have D:=high_den_lower G ha hW
  rw [high_chg_eq G ha p q]
  calc
    _≤Fmod G α t/|G.L (uniformPower α W)|:=div_le_div_of_nonneg_right H (abs_nonneg _)
    _≤Fmod G α t/|G.L (uniformPower α 2)|:=
      div_le_div_of_nonneg_left (Fmod_nonneg G B ha0 ((tv_nonneg p q).trans ht)) D.1 D.2

lemma high_mod_upper (G:GroupLog) (B:FiniteEndpoint G) {α t:ℝ} (ha:1<α) (ht:0≤t) :
    omega G α t≤Fmod G α t/|G.L (uniformPower α 2)|:=
  omega_le G ht (fun W hW p q hq=>high_chg_upper G B ha hW p q hq)

lemma F_spike_tendsto (G:GroupLog) (B:FiniteEndpoint G) {α u:ℝ} (ha:1<α) (u0:0≤u) (u1:u≤1) :
    Tendsto (fun n:ℕ=>F G α (lp α (spike n u u0 u1))) atTop (𝓝 (F G α u)):=by
  have ha0:0<α:=by linarith
  have H:=spike_lp_tendsto ha u0 u1
  have H':Tendsto (fun n:ℕ=>lp α (spike n u u0 u1)) atTop (𝓝[Icc 0 1] u):=
    tendsto_nhdsWithin_iff.mpr ⟨H,Filter.Eventually.of_forall (fun n=>⟨(lp_pos ha0 _).le,lp_le_one (by omega) ha _⟩)⟩
  exact ((F_continuous G B ha0) u ⟨u0,u1⟩).tendsto.comp H'

lemma high_Fdiff_lower (G:GroupLog) (B:FiniteEndpoint G) {α t u v:ℝ} (ha:1<α)
    (hu:u∈Icc 0 1) (hv:v∈Icc 0 1) (ht:|u-v|≤t) :
    |F G α u-F G α v|≤(-lower G)*omega G α t:=by
  have ha0:0<α:=by linarith
  have H:=((F_spike_tendsto G B ha hu.1 hu.2).sub (F_spike_tendsto G B ha hv.1 hv.2)).abs
  apply le_of_tendsto H
  apply Filter.Eventually.of_forall
  intro n
  let W:=n+1+1
  let p:=spike n u hu.1 hu.2
  let q:=spike n v hv.1 hv.2
  have hW:2≤W:=by unfold W;omega
  have htv:tv p q≤t:=by unfold p q;rw [spike_tv];exact ht
  have Hc:=chg_le_omega G ha0 (ne_of_gt ha) hW p q htv
  rw [high_chg_eq G ha p q] at Hc
  have D:=uniformPower_high hW ha
  have d:G.L (uniformPower α W)<0:=L_neg D.1 D.2
  have den:0 < |G.L (uniformPower α W)|:=abs_pos.mpr d.ne
  have hd:|G.L (uniformPower α W)|≤-lower G:=by
    rw [abs_of_neg d]
    exact neg_le_neg (lower_le_L G B D.1)
  have hω:0≤omega G α t:=(chg_nonneg G α p q).trans (chg_le_omega G ha0 ha.ne' hW p q htv)
  exact ((div_le_iff₀ den).mp Hc).trans (by
    rw [mul_comm (-(lower G))];exact mul_le_mul_of_nonneg_left hd hω)

/-- Exact two-sided quantitative modulus comparison above order one. -/
theorem high_mod_comparison (G:GroupLog) (B:FiniteEndpoint G) {α t:ℝ} (ha:1<α) (ht:0≤t) :
    Fmod G α t/|lower G|≤omega G α t ∧ omega G α t≤Fmod G α t/|G.L (uniformPower α 2)|:=by
  have H:=Fmod_le G ht (fun u hu v hv h=>high_Fdiff_lower G B ha hu hv h)
  rw [abs_of_neg (lower_neg G B)]
  exact ⟨(div_le_iff₀ (by linarith [lower_neg G B])).mpr (by simpa [mul_comm] using H),
    high_mod_upper G B ha ht⟩

theorem finite_endpoint_stable (G:GroupLog) (B:FiniteEndpoint G) {α:ℝ} (ha:1<α) :
    Stable G α:=by
  intro ε hε
  have hD:0 < |G.L (uniformPower α 2)|:=(high_den_lower G ha (by omega : 2≤2)).1
  obtain ⟨δ,hδ,H⟩:=Fmod_small G B (by linarith : 0<α) (mul_pos (by linarith : 0<ε/2) hD)
  refine ⟨δ,hδ,?_⟩
  intro W hW p q hq
  have I:=high_chg_upper G B ha hW p q hq
  have J:=I.trans (div_le_div_of_nonneg_right H hD.le)
  rw [mul_div_cancel_right₀ _ hD.ne'] at J
  linarith
end ZE
