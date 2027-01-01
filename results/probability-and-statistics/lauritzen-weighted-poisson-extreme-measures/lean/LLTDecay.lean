import OuterFreq
import Characteristic
import Central
import OuterL1

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Topology
namespace Lauritzen

def scaledPsi (q:ℝ) (h n:ℕ) (v:ℝ) : ℂ := psi q h n (v/sigma q h n)
def fullPsi (q:ℝ) (h n:ℕ) : ℝ→ℂ := (Set.Icc (-(Real.pi*sigma q h n)) (Real.pi*sigma q h n)).indicator (scaledPsi q h n)
def l1Error (q:ℝ) (h n:ℕ) : ℝ := ∫ v:ℝ, ‖fullPsi q h n v-gaussChar v‖
def outerEnvelope (q:ℝ) (n:ℕ) : ℝ :=
  if q≤1 then Real.exp (-tailC*(effective q n:ℝ))
  else Real.exp (-tailC*max (n:ℝ) (q^(n-1)/(n:ℝ)^2))
lemma envelope_nonneg (q:ℝ) (n:ℕ) : 0≤outerEnvelope q n := by unfold outerEnvelope; split <;> positivity
lemma scaledPsi_continuous (q:ℝ) (h n:ℕ) : Continuous (scaledPsi q h n) := (psi_continuous q h n).comp (continuous_id.div_const _)
lemma gauss_continuous : Continuous gaussChar := by unfold gaussChar; fun_prop
lemma gauss_integrable : Integrable gaussChar := by
  apply (integrable_norm_iff gauss_continuous.aestronglyMeasurable).mp
  have he : (fun v:ℝ=>‖gaussChar v‖) = fun v=>Real.exp (-(1/2:ℝ)*v^2) := by
    funext v; unfold gaussChar; rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]; congr 1; ring
  change Integrable (fun v:ℝ=>‖gaussChar v‖)
  rw [he]; exact integrable_exp_neg_mul_sq (show 0<(1:ℝ)/2 by norm_num)
lemma fullPsi_integrable (q:ℝ) (h n:ℕ) : Integrable (fullPsi q h n) :=
  (integrable_indicator_iff measurableSet_Icc).mpr ((scaledPsi_continuous q h n).integrableOn_Icc)
lemma l1Error_nonneg (q:ℝ) (h n:ℕ) : 0≤l1Error q h n := integral_nonneg (fun _=>norm_nonneg _)

lemma polynomial_exp_tendsto {a:ℕ→ℝ} (ha:Tendsto a atTop atTop) {c:ℝ} (hc:0<c) (p:ℕ) :
    Tendsto (fun i=>a i^p*Real.exp (-c*a i)) atTop (𝓝 0) := by
  have hca : Tendsto (fun i=>c*a i) atTop atTop:=Tendsto.const_mul_atTop hc ha
  have H := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p).comp hca).div_const (c^p)
  simp only [zero_div] at H
  apply H.congr
  intro i
  change (c*a i)^p*Real.exp (-(c*a i))/c^p=a i^p*Real.exp (-c*a i)
  rw [mul_pow]; field_simp [hc.ne'] <;> ring

lemma envelope_bound {q:ℝ} (hq:0<q) {h n:ℕ} (hm:8*(h+1)≤effective q n) :
    sigma q h n*outerEnvelope q n ≤
      12*(effective q n:ℝ)^2*Real.exp (-tailC*(effective q n:ℝ)) +
      (2/tailC)*(n:ℝ)^4*Real.exp (-tailC*(n:ℝ)/2) := by
  have hm0 : 0<effective q n:=by omega
  by_cases hq1:q≤1
  · rw [outerEnvelope,if_pos hq1]
    exact (mul_le_mul_of_nonneg_right (sigma_upper_small hq.le hq1 hm0) (Real.exp_pos _).le).trans (le_add_of_nonneg_right (by unfold tailC trigC; positivity))
  · rw [outerEnvelope,if_neg hq1]
    have he:effective q n=n:=effective_eq (by linarith) n
    have hn:2≤n:=by rw [he] at hm; omega
    have hnR : 0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
    let x := q^(n-1)/(n:ℝ)^2
    have hs : sigma q h n≤(n:ℝ)^4*x := by
      have H:=sigma_upper_large (by linarith : 1≤q) (h:=h) hn
      convert H using 1; unfold x; field_simp [hnR.ne']
    have H:=tail_bound tailC_pos (show 0≤x by unfold x; positivity) hs
    exact H.trans (le_add_of_nonneg_left (by positivity))

lemma scaled_central_bound {q:ℝ} (hq:0<q) {h n:ℕ} (hm:8*(h+1)≤effective q n) (v:ℝ)
    (hv:|v|≤sigma q h n/(effective q n:ℝ)) :
    ‖scaledPsi q h n v‖≤Real.exp (-(trigC/2048)*v^2) := by
  have hm0:0<effective q n:=by omega
  have hn:h<n:=by have H:=effective_le q n; omega
  have hs:=sigma_pos hq hn
  have hmR:0<(effective q n:ℝ):=by exact_mod_cast hm0
  have Hv : |v/sigma q h n| * (effective q n:ℝ)≤1 := by
    rw [abs_div,abs_of_pos hs]
    have Hv' := (le_div_iff₀ hmR).mp hv
    rw [div_mul_eq_mul_div,div_le_iff₀ hs,one_mul]; exact Hv'
  have H:=phase_effective_central hq.le (h:=h) (n:=n) (by omega) hm0 (v/sigma q h n) Hv
  have he : (trigC/2048)*moment 2 q h n*(v/sigma q h n)^2=(trigC/2048)*v^2 := by
    rw [←sigma_sq hq.le]; field_simp [hs.ne']
  rw [he] at H
  rw [scaledPsi,psi_norm]
  exact Real.exp_le_exp.mpr (by linarith)

lemma scaled_outer_bound {q:ℝ} (hq:0<q) {h n:ℕ} (hm:8*(h+1)≤effective q n) (v:ℝ)
    (ha:sigma q h n/(effective q n:ℝ)< |v|) (hb:|v|≤Real.pi*sigma q h n) :
    ‖scaledPsi q h n v‖≤outerEnvelope q n := by
  have hn:h<n:=by have H:=effective_le q n; omega
  have hs:=sigma_pos hq hn
  have hmR:0<(effective q n:ℝ):=by exact_mod_cast (show 0<effective q n by omega)
  have Ha : 1≤(effective q n:ℝ)* |v/sigma q h n| := by
    rw [abs_div,abs_of_pos hs,←mul_div_assoc,le_div_iff₀ hs,one_mul]
    linarith [(div_lt_iff₀ hmR).mp ha]
  have Hb : |v/sigma q h n|≤Real.pi := by rw [abs_div,abs_of_pos hs,div_le_iff₀ hs]; exact hb
  rw [scaledPsi,psi_norm,outerEnvelope]
  split_ifs with hq1
  · apply Real.exp_le_exp.mpr
    have H:=phase_outer hq.le hm (v/sigma q h n) Ha Hb
    unfold tailC; linarith
  · have he:effective q n=n:=effective_eq (by linarith) n
    rw [he] at hm Ha
    have H:=phase_outer_large (by linarith : 1≤q) hm (v/sigma q h n) Ha Hb
    exact Real.exp_le_exp.mpr (by linarith)

-- Novel integrated characteristic estimate, with all q regimes covered.
theorem l1_error_limit {q:ℕ→ℝ} {n:ℕ→ℕ} (h:ℕ) (hq:∀ᶠ i in atTop,0<q i)
    (hn:Tendsto n atTop atTop) (hm:Tendsto (fun i=>moment 1 (q i) 0 (n i)) atTop atTop) :
    Tendsto (fun i=>l1Error (q i) h (n i)) atTop (𝓝 0) := by
  let m:=fun i=>effective (q i) (n i)
  let σ:=fun i=>sigma (q i) h (n i)
  let a:=fun i=>σ i/(m i:ℝ)
  let b:=fun i=>Real.pi*σ i
  let f:=fun i=>scaledPsi (q i) h (n i)
  let ε:=fun i=>outerEnvelope (q i) (n i)
  let C:=fun i=>(Icc (-a i) (a i)).indicator (f i)
  obtain ⟨hm',hs,ha,ht⟩:=scale_limits h hq hn hm
  have hb : ∀ᶠ i in atTop,8*(h+1)≤m i := (tendsto_atTop.1 hm') _
  have hh : ∀ᶠ i in atTop,h<n i := (tendsto_atTop.1 hn) (h+1) |>.mono (fun i H=>by omega)
  have hG : Integrable (fun v:ℝ=>Real.exp (-(trigC/2048)*v^2)) := integrable_exp_neg_mul_sq (show 0<trigC/2048 from div_pos trigC_pos (by norm_num))
  have hcent : Tendsto (fun i=>∫ v:ℝ, ‖C i v-gaussChar v‖) atTop (𝓝 0) :=
    centralL1 f gaussChar a _ (fun i=>scaledPsi_continuous ..) gauss_continuous hG ha
      (fun v=>scaled_psi_limit h v hq hh ht) (by filter_upwards [hq,hb] with i hqi hbi; intro v hv; exact scaled_central_bound hqi hbi v hv)
  have hsmall:= (polynomial_exp_tendsto (tendsto_natCast_atTop_atTop.comp hm') tailC_pos 2).const_mul (12:ℝ)
  have hlarge:= (polynomial_exp_tendsto (tendsto_natCast_atTop_atTop.comp hn) (show 0<tailC/2 by linarith [tailC_pos]) 4).const_mul (2/tailC)
  have htot := hsmall.add hlarge
  have hEnv : Tendsto (fun i=>σ i*ε i) atTop (𝓝 0) := by
    have H : Tendsto (fun i=>12*(m i:ℝ)^2*Real.exp (-tailC*(m i:ℝ))+(2/tailC)*(n i:ℝ)^4*Real.exp (-tailC*(n i:ℝ)/2)) atTop (𝓝 0) := by
      have E : ∀ i:ℕ, - (tailC/2)*(n i:ℝ) = -tailC*(n i:ℝ)/2 := by intro i; ring
      simpa [Function.comp_def,m,mul_zero,add_zero,←mul_assoc,E] using htot
    apply squeeze_zero' (Eventually.of_forall fun i=>mul_nonneg (Real.sqrt_nonneg _) (envelope_nonneg _ _)) _ H
    filter_upwards [hq,hb] with i hqi hbi
    exact envelope_bound hqi hbi
  have hout : Tendsto (fun i=>2*b i*ε i) atTop (𝓝 0) := by
    have H:=hEnv.const_mul (2*Real.pi)
    simpa [b,mul_assoc] using H
  have hsum:=hcent.add hout
  rw [add_zero] at hsum
  apply squeeze_zero' (Eventually.of_forall fun i=>l1Error_nonneg _ _ _) _ hsum
  filter_upwards [hq,hb,hh] with i hqi hbi hhi
  have hmi: (1:ℝ)≤(m i:ℝ):=by exact_mod_cast (show 1≤m i by omega)
  have hσ:0<σ i:=sigma_pos hqi hhi
  have hab:a i≤b i:=by
    change σ i/(m i:ℝ)≤Real.pi*σ i
    apply (div_le_iff₀ (by linarith : 0<(m i:ℝ))).mpr
    have H:=mul_le_mul_of_nonneg_right (show (1:ℝ)≤Real.pi by linarith [Real.pi_gt_three]) hσ.le
    have H' := mul_le_mul_of_nonneg_left hmi (show 0≤Real.pi*σ i by positivity)
    linarith
  have houter:=outerL1 (f i) (a i) (b i) (ε i) hab (by unfold b; positivity) (envelope_nonneg _ _) (scaledPsi_continuous ..)
    (fun v hv hvb=>scaled_outer_bound hqi hbi v hv hvb)
  have hF : Integrable (fullPsi (q i) h (n i)) := fullPsi_integrable ..
  have hC : Integrable (C i) := (integrable_indicator_iff measurableSet_Icc).mpr ((scaledPsi_continuous ..).integrableOn_Icc)
  have hc : Integrable (fun v:ℝ=>‖C i v-gaussChar v‖) := (hC.sub gauss_integrable).norm
  have ho : Integrable (fun v:ℝ=>‖fullPsi (q i) h (n i) v-C i v‖) := (hF.sub hC).norm
  have Hmono : l1Error (q i) h (n i) ≤ (∫ v:ℝ,‖C i v-gaussChar v‖+‖fullPsi (q i) h (n i) v-C i v‖) := by
    unfold l1Error
    apply integral_mono (hF.sub gauss_integrable).norm (hc.add ho)
    intro v
    change ‖fullPsi (q i) h (n i) v-gaussChar v‖≤_
    have he : fullPsi (q i) h (n i) v-gaussChar v = (fullPsi (q i) h (n i) v-C i v)+(C i v-gaussChar v) := by ring
    rw [he]; exact (norm_add_le _ _).trans_eq (add_comm _ _)
  rw [integral_add hc ho] at Hmono
  change (∫ v:ℝ,‖fullPsi (q i) h (n i) v-C i v‖)≤2*b i*ε i at houter
  exact Hmono.trans (add_le_add_right houter _)
end Lauritzen
