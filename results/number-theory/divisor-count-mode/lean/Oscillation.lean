import Consequences

noncomputable section
open Filter Finset Set Real Metric
open scoped BigOperators Topology
namespace DivisorMode

def modalRatio (M:ℕ→ℕ) (x:ℕ):ℝ := (M x:ℝ)/(Real.log x)^Real.log 2
lemma modalRatio_eq {M:ℕ→ℕ} {x:ℕ} (hx:1<x) (hp:powTwo (M x)) : modalRatio M x=Real.exp (((val (M x):ℝ)-lam x)*Real.log 2):=by
  have hx':1<(x:ℝ):=by exact_mod_cast hx
  unfold modalRatio lam
  have H:(M x:ℝ)=(2:ℝ)^(val (M x)):=by exact_mod_cast hp
  rw [H,Real.rpow_def_of_pos (Real.log_pos hx')]
  rw [show (2:ℝ)^(val (M x))=Real.exp ((val (M x):ℝ)*Real.log 2) by rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)],←Real.exp_sub]
  congr 1; ring

-- Prescribe ANY interior fractional part alpha. No tie-breaking convention
-- occurs: eventually every modal exponent on the chosen subsequence is m.
theorem modal_subsequence (sd:SelbergPrior) (st:StirlingPrior) (hq:SquarefreePrior)
    (ha:Differentiable ℂ A) (hf:Differentiable ℂ F) {α:ℝ} (hα:0<α) (hα':α<1):
    ∃ seq:ℕ→ℕ,Tendsto seq atTop atTop ∧
      (∀ᶠ m:ℕ in atTop,∀ d,Mode (seq m) d→powTwo d ∧ val d=m) ∧
      ∀ M:ℕ→ℕ,(∀ x,Mode x (M x))→Tendsto (fun m=>modalRatio M (seq m)) atTop (𝓝 (Real.exp ((c-α)*Real.log 2))) :=by
  let g:ℕ→ℝ:=fun m=>(m:ℝ)+α-c
  have hg:Tendsto g atTop atTop:=by
    apply Filter.tendsto_atTop.2; intro b
    have ht:Tendsto (fun m:ℕ=>(m:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (eventually_ge_atTop (b-α+c))] with m hm
    change b≤(m:ℝ)+α-c; linarith
  obtain ⟨seq,hseq,hgap⟩:=crossingSeq lam g lam_tendsto hg (by simpa only [lam] using loglogGap)
  obtain ⟨K,hK,H⟩:=locate_modes sd st hq ha hf
  let δ:=min α (1-α)/2
  have hδ:0<δ:=by unfold δ; positivity
  have hδ1:δ<α:=by unfold δ; linarith [min_le_left α (1-α)]
  have hδ2:α<1-δ:=by unfold δ; linarith [min_le_right α (1-α)]
  have Hlarge:Tendsto (fun m=>lam (seq m)) atTop atTop:=lam_tendsto.comp hseq
  have Hgap:∀ᶠ m:ℕ in atTop,|lam (seq m)+c-((m:ℝ)+α)|≤δ/2:=by
    have H0:=Metric.tendsto_nhds.mp hgap (δ/2) (by positivity)
    filter_upwards [H0] with m hm
    rw [Real.dist_eq,sub_zero] at hm
    exact (show |lam (seq m)+c-((m:ℝ)+α)|=|lam (seq m)-g m| by congr 1; unfold g; ring).le.trans hm.le
  have Hsmall:∀ᶠ m:ℕ in atTop,K/lam (seq m)≤δ/2:=by
    filter_upwards [Hlarge.eventually (eventually_gt_atTop (2*K/δ))] with m hm
    have hp:0<lam (seq m):=lt_trans (by positivity) hm
    apply (div_le_iff₀ hp).mpr
    have HH:2*K<lam (seq m)*δ:=(div_lt_iff₀ hδ).mp hm
    linarith [mul_comm (lam (seq m)) δ]
  have Hmode:∀ᶠ m:ℕ in atTop,∀ d,Mode (seq m) d→powTwo d ∧ val d=m:=by
    filter_upwards [hseq.eventually H,Hgap,Hsmall] with m hm hg hs
    intro d hd
    obtain ⟨hp,hlo,hhi⟩:=hm d hd
    exact ⟨hp,interiorRound hδ1 hδ2 hg (by linarith) (by linarith)⟩
  refine ⟨seq,hseq,Hmode,?_⟩
  intro M hm
  have HE:Tendsto (fun m:ℕ=>(c-α)-(lam (seq m)-g m)) atTop (𝓝 (c-α)):=by simpa using tendsto_const_nhds.sub hgap
  have HT:Tendsto (fun m:ℕ=>(m:ℝ)-lam (seq m)) atTop (𝓝 (c-α)):=by
    apply HE.congr; intro m; unfold g; ring
  have HH: Tendsto (fun m:ℕ=>Real.exp (((m:ℝ)-lam (seq m))*Real.log 2)) atTop (𝓝 (Real.exp ((c-α)*Real.log 2))):=Real.continuous_exp.continuousAt.tendsto.comp (HT.mul_const _)
  apply HH.congr' _
  filter_upwards [Hmode,hseq.eventually (eventually_gt_atTop (1:ℕ))] with m hn hl
  obtain ⟨hp,he⟩:=hn (M (seq m)) (hm (seq m))
  rw [modalRatio_eq hl hp,he]

theorem no_modal_constant_limit (sd:SelbergPrior) (st:StirlingPrior) (hq:SquarefreePrior)
    (ha:Differentiable ℂ A) (hf:Differentiable ℂ F) {M:ℕ→ℕ} (hm:∀ x,Mode x (M x)):
    ¬∃ L:ℝ,Tendsto (modalRatio M) atTop (𝓝 L):=by
  rintro ⟨L,hL⟩
  obtain ⟨s,hs,_,H1⟩:=modal_subsequence sd st hq ha hf (α:=1/4) (by norm_num) (by norm_num)
  obtain ⟨t,ht,_,H2⟩:=modal_subsequence sd st hq ha hf (α:=3/4) (by norm_num) (by norm_num)
  have he1:=tendsto_nhds_unique (hL.comp hs) (H1 M hm)
  have he2:=tendsto_nhds_unique (hL.comp ht) (H2 M hm)
  have hEq:Real.exp ((c-1/4)*Real.log 2)=Real.exp ((c-3/4)*Real.log 2):=he1.symm.trans he2
  have hlt : (c-3/4)*Real.log 2<(c-1/4)*Real.log 2:=mul_lt_mul_of_pos_right (by linarith) (Real.log_pos (by norm_num))
  exact (Real.exp_lt_exp.mpr hlt).ne hEq.symm
-- Explicit logarithmic order as in the pinned note.
theorem modal_log_order (sd:SelbergPrior) (st:StirlingPrior) (hq:SquarefreePrior)
    (ha:Differentiable ℂ A) (hf:Differentiable ℂ F) {M:ℕ→ℕ} (hm:∀ x,Mode x (M x)):
    ∃ B:ℝ,0≤B ∧ ∀ᶠ x:ℕ in atTop,|Real.log (M x:ℝ)-Real.log 2*lam x|≤B:=by
  obtain ⟨D,hD,H⟩:=mode_offset sd st hq ha hf hm
  refine ⟨D*Real.log 2,by positivity,?_⟩
  filter_upwards [H,all_modes_power sd st hq ha hf] with x hx hpow
  have hp:(M x:ℝ)=(2:ℝ)^(val (M x)):=by exact_mod_cast hpow _ (hm x)
  rw [hp,Real.log_pow,show (val (M x):ℝ)*Real.log 2-Real.log 2*lam x=((val (M x):ℝ)-lam x)*Real.log 2 by ring,abs_mul,abs_of_pos (Real.log_pos (by norm_num : (1:ℝ)<2))]
  exact mul_le_mul_of_nonneg_right hx (Real.log_nonneg (by norm_num))
end DivisorMode
