import Near

noncomputable section
open Filter Finset Set Real
open scoped BigOperators Topology
namespace DivisorMode

lemma real_sd_F (sd:SelbergPrior) (st:StirlingPrior) (hd:Differentiable ℂ F):RealExpanded Fc F:=
  real_expand polyF_coeff (transfer_expansion hd (sdF sd) st)
lemma polyB_coeff (x k:ℕ):((polyA x)-(polyF x)).coeff k=(Bc x k:ℂ):=by
  rw [Polynomial.coeff_sub,polyA_coeff,polyF_coeff,Ac_split]; push_cast; ring
lemma real_sd_B (sd:SelbergPrior) (st:StirlingPrior) (ha:Differentiable ℂ A) (hf:Differentiable ℂ F):RealExpanded Bc B:=
  real_expand polyB_coeff (transfer_expansion (ha.sub hf) (sdB sd) st)

theorem mode_near_one (sd:SelbergPrior) (st:StirlingPrior) (hq:SquarefreePrior) (hf:Differentiable ℂ F) {ε:ℝ} (he:0<ε) :
    ∀ᶠ x:ℕ in atTop,∀ d:ℕ,Mode x d→|(val d:ℝ)/lam x-1|<ε:=by
  have hC:=C_gt_half sd hq
  have H:=floor_count_limit hf (real_sd_F sd st hf) st
  have hH:∀ᶠ x:ℕ in atTop,1/2<scale x*(Fc x ⌊lam x⌋₊:ℝ):=H.eventually (Ioi_mem_nhds hC)
  filter_upwards [hH,valuation_tail sd he (by norm_num : (0:ℝ)<1/4)] with x hfirst htail
  intro d hd
  have lo:scale x*(Fc x ⌊lam x⌋₊:ℝ)≤scale x*(freq x d:ℝ):=mul_le_mul_of_nonneg_left (by exact_mod_cast hd (2^⌊lam x⌋₊)) (scale_nonneg x)
  by_contra! hbad
  have Hcast:(freq x d:ℝ)≤Ac x (val d):=by exact_mod_cast freq_le_Ac x d
  have up:= (mul_le_mul_of_nonneg_left Hcast (scale_nonneg x)).trans (htail (val d) hbad)
  linarith

theorem all_modes_power (sd:SelbergPrior) (st:StirlingPrior) (hq:SquarefreePrior)
    (ha:Differentiable ℂ A) (hf:Differentiable ℂ F) : ∀ᶠ x:ℕ in atTop,∀ d:ℕ,Mode x d→powTwo d:=by
  have hC:=C_gt_half sd hq
  have hCu:=C_le_one sd
  let η:ℝ:=(C-1/2)/4
  have hη:0<η:=by unfold η;linarith
  obtain ⟨δ,hδ,_,H⟩:=ratio_near_one (ha.sub hf) (real_sd_B sd st ha hf) hη
  have Hfloor:∀ᶠ x:ℕ in atTop,1/2<scale x*(Fc x ⌊lam x⌋₊:ℝ):=(floor_count_limit hf (real_sd_F sd st hf) st).eventually (Ioi_mem_nhds hC)
  have Hpois:∀ᶠ x:ℕ in atTop,scaledPois x ⌊lam x⌋₊≤1+η:=(floor_scaled_pois st).eventually (Iic_mem_nhds (by linarith))
  filter_upwards [H,Hfloor,Hpois,mode_near_one sd st hq hf hδ,eventually_gt_atTop (0:ℕ),lam_eventually_pos] with x hn hb hp hr hx hl
  intro d hd
  by_contra hpow
  have hk:=hr d hd
  have hnear:=hn (val d) hk
  have hB:realF B 1=1-C:=by change (A 1-F 1).re=1-(F 1).re; rw [Complex.sub_re,A_one sd,Complex.one_re]
  change |ratioCount Bc x (val d)-realF B 1|≤η at hnear
  rw [hB] at hnear
  have hcoef:ratioCount Bc x (val d)≤1-C+η:=by linarith [(abs_le.mp hnear).2]
  have hcoef0:0≤ratioCount Bc x (val d):=by unfold ratioCount; exact div_nonneg (by positivity) (mul_nonneg (by positivity) (pois_pos hl _).le)
  have hs:scaledPois x (val d)≤1+η:=
    (mul_le_mul_of_nonneg_left (pois_le_floor hl _) (Real.sqrt_nonneg _)).trans hp
  have hs0:0≤scaledPois x (val d):=by unfold scaledPois; exact mul_nonneg (Real.sqrt_nonneg _) (pois_pos hl _).le
  have hcb:1-C+η≤1/2:=by unfold η;linarith
  have hprod:scaledPois x (val d)*ratioCount Bc x (val d)≤1/2:=by
    calc
      _≤(1+η)*(1-C+η):=mul_le_mul hs hcoef hcoef0 (by positivity)
      _≤_:=by unfold η; nlinarith [sq_nonneg (C-1/2),mul_nonneg (show 0≤C-1/2 by linarith) (show 0≤1-C by linarith)]
  have Hcast:(freq x d:ℝ)≤Bc x (val d):=by exact_mod_cast freq_le_Bc x d hpow
  have Hupper:scale x*(freq x d:ℝ)≤1/2:=(mul_le_mul_of_nonneg_left Hcast (scale_nonneg x)).trans (by rw [scale_ratio hx hl];exact hprod)
  have Hlower:scale x*(Fc x ⌊lam x⌋₊:ℝ)≤scale x*(freq x d:ℝ):=mul_le_mul_of_nonneg_left (by exact_mod_cast hd (2^⌊lam x⌋₊)) (scale_nonneg x)
  linarith
end DivisorMode
