import Location
import Cross
import LogGap
import Round

noncomputable section
open Filter Finset Set Real Metric
open scoped BigOperators Topology
namespace DivisorMode

def modeChoice (x:ℕ):ℕ:=Classical.choose (mode_exists x)
lemma modeChoice_ok (x:ℕ):Mode x (modeChoice x):=Classical.choose_spec (mode_exists x)
def maxFreq (x:ℕ):ℕ:=freq x (modeChoice x)
lemma mode_freq_eq {x d:ℕ} (h:Mode x d):freq x d=maxFreq x:=le_antisymm (modeChoice_ok x d) (h (modeChoice x))

-- Exact rounding and all ties, with arbitrary positive tolerance < 1/2.
lemma rounding_bounds {l c t:ℝ} {k:ℕ} (hq:0≤l+c) (ht:0≤t)
    (hlo:l+c-1-t≤(k:ℝ)) (hhi:(k:ℝ)≤l+c+t)
    (hd:∀ m:ℤ, t< |l+c-(m:ℝ)|):k=⌊l+c⌋₊:=by
  let j:=⌊l+c⌋₊
  have hj: (j:ℝ)≤l+c:=Nat.floor_le hq
  have hj':l+c<(j:ℝ)+1:=Nat.lt_floor_add_one _
  have H1:=hd (j:ℤ); push_cast at H1
  rw [abs_of_nonneg (by linarith : 0≤l+c-(j:ℝ))] at H1
  have H2:=hd ((j:ℤ)+1); push_cast at H2
  rw [abs_of_neg (by linarith : l+c-((j:ℝ)+1)<0)] at H2
  have up:(k:ℝ)<(j:ℝ)+1:=by linarith
  have dn:(j:ℝ)<(k:ℝ)+1:=by linarith
  have up':k<j+1:=by exact_mod_cast up
  have dn':j<k+1:=by exact_mod_cast dn
  omega
lemma no_wide_ties {s t:ℝ} {k j:ℕ} (ht:t<1/2)
    (hlo:s-1-t≤(k:ℝ)) (hhi:(k:ℝ)≤s+t)
    (hlo':s-1-t≤(j:ℝ)) (hhi':(j:ℝ)≤s+t) : k≤j+1 ∧ j≤k+1 :=by
  have H1:(k:ℝ)<(j:ℝ)+2:=by linarith
  have H2:(j:ℝ)<(k:ℝ)+2:=by linarith
  have H1':k<j+2:=by exact_mod_cast H1
  have H2':j<k+2:=by exact_mod_cast H2
  omega

-- All modes satisfy the precise original rounding uncertainty.
theorem mode_rounding (sd:SelbergPrior) (st:StirlingPrior) (hq:SquarefreePrior)
    (ha:Differentiable ℂ A) (hf:Differentiable ℂ F) : ∃ K:ℝ,0<K ∧
    ∀ᶠ x:ℕ in atTop,
      (∀ d,Mode x d→powTwo d ∧ lam x+c-1-K/lam x≤(val d:ℝ) ∧ (val d:ℝ)≤lam x+c+K/lam x) ∧
      (∀ d,Mode x d→(∀ m:ℤ,K/lam x< |lam x+c-(m:ℝ)|)→val d=⌊lam x+c⌋₊) ∧
      (∀ d e,Mode x d→Mode x e→val d≤val e+1 ∧ val e≤val d+1):=by
  obtain ⟨K,hK,H⟩:=locate_modes sd st hq ha hf
  refine ⟨K,hK,?_⟩
  filter_upwards [H,lam_tendsto.eventually (eventually_gt_atTop (max 1 (max (-c) (2*K))))] with x hx hlarge
  have hl:0<lam x:=lt_trans (by norm_num) ((le_max_left _ _).trans_lt hlarge)
  have hc:0≤lam x+c:=by linarith [((le_max_left (-c) (2*K)).trans (le_max_right (1:ℝ) _)).trans_lt hlarge]
  have hsmall:K/lam x<1/2:=(div_lt_iff₀ hl).mpr (by linarith [((le_max_right (-c) (2*K)).trans (le_max_right (1:ℝ) _)).trans_lt hlarge])
  refine ⟨hx,?_,?_⟩
  · intro d hd hdist; obtain ⟨_,hlo,hhi⟩:=hx d hd
    exact rounding_bounds hc (by positivity) hlo hhi hdist
  · intro d e hd he; obtain ⟨_,hl1,hh1⟩:=hx d hd; obtain ⟨_,hl2,hh2⟩:=hx e he
    exact no_wide_ties hsmall hl1 hh1 hl2 hh2

-- The bounded offset implies central Poisson asymptotic for every selection.
lemma mode_offset (sd:SelbergPrior) (st:StirlingPrior) (hq:SquarefreePrior) (ha:Differentiable ℂ A) (hf:Differentiable ℂ F)
    {M:ℕ→ℕ} (hm:∀ x,Mode x (M x)):∃ D:ℝ,0≤D ∧ ∀ᶠ x:ℕ in atTop,|(val (M x):ℝ)-lam x|≤D:=by
  obtain ⟨K,hK,H⟩:=locate_modes sd st hq ha hf
  refine ⟨|c|+1+K,by positivity,?_⟩
  filter_upwards [H,lam_tendsto.eventually (eventually_ge_atTop (1:ℝ))] with x hx hl
  obtain ⟨_,hlo,hhi⟩:=hx (M x) (hm x)
  have H0:K/lam x≤K:=(div_le_iff₀ (by linarith : 0<lam x)).mpr (by nlinarith)
  exact abs_le.mpr ⟨by linarith [neg_abs_le c],by linarith [le_abs_self c]⟩

lemma mode_ratio_limit (sd:SelbergPrior) (st:StirlingPrior) (hq:SquarefreePrior) (hf:Differentiable ℂ F)
    {M:ℕ→ℕ} (hm:∀ x,Mode x (M x)) : Tendsto (fun x:ℕ=>ratioCount Fc x (val (M x))) atTop (𝓝 C):=by
  apply Metric.tendsto_nhds.mpr; intro ε hε
  obtain ⟨δ,hδ,_,H⟩:=ratio_near_one hf (real_sd_F sd st hf) (show 0<ε/2 by positivity)
  filter_upwards [H,mode_near_one sd st hq hf hδ] with x h1 h2
  rw [Real.dist_eq]; exact (h1 _ (h2 _ (hm x))).trans_lt (by linarith)

theorem maximum_frequency (sd:SelbergPrior) (st:StirlingPrior) (hq:SquarefreePrior)
    (ha:Differentiable ℂ A) (hf:Differentiable ℂ F) : Tendsto (fun x:ℕ=>scale x*(maxFreq x:ℝ)) atTop (𝓝 C):=by
  obtain ⟨D,hD,H⟩:=mode_offset sd st hq ha hf modeChoice_ok
  have HP : Tendsto (fun x:ℕ=>scaledPois x (val (modeChoice x))) atTop (𝓝 1):=central_poisson st lam_tendsto H
  have HQ:=mode_ratio_limit sd st hq hf modeChoice_ok
  have HT:Tendsto (fun x:ℕ=>scaledPois x (val (modeChoice x))*ratioCount Fc x (val (modeChoice x))) atTop (𝓝 C):=by simpa only [one_mul,Pi.mul_apply] using HP.mul HQ
  apply HT.congr' _
  filter_upwards [all_modes_power sd st hq ha hf,eventually_gt_atTop (0:ℕ),lam_eventually_pos] with x hpow hx hl
  have hp:=hpow _ (modeChoice_ok x)
  rw [←scale_ratio hx hl,maxFreq]
  exact congrArg (fun n:ℕ=>scale x*(n:ℝ)) (show Fc x (val (modeChoice x))=freq x (modeChoice x) by rw [←freq_power,←hp])
end DivisorMode
