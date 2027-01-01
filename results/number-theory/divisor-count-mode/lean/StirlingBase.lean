import Saddle
import Poisson
import SD

noncomputable section
open Filter Finset Set Real
open scoped BigOperators Topology
namespace DivisorMode

-- Classical Stirling formula, e.g. NIST DLMF (5.11.3); equivalent to the
-- pinned Mathlib.Analysis.SpecialFunctions.Stirling.factorial_isEquivalent_stirling
-- (source inspected; module not cached).
def stirlingRatio (k:ℕ) : ℝ := (k.factorial:ℝ)/(Real.sqrt (2*Real.pi*(k:ℝ))*(k:ℝ)^k*Real.exp (-(k:ℝ)))
def StirlingPrior : Prop := Tendsto stirlingRatio atTop (𝓝 1)
lemma stirling_eq {k:ℕ} (hk:0<k) : (k.factorial:ℝ)=stirlingRatio k*Real.sqrt (2*Real.pi*(k:ℝ))*(k:ℝ)^k*Real.exp (-(k:ℝ)):=by
  unfold stirlingRatio; field_simp [show Real.sqrt (2*Real.pi*(k:ℝ))≠0 from (Real.sqrt_pos.mpr (by positivity)).ne',show (k:ℝ)≠0 by positivity] <;> ring
lemma stirling_upper (h:StirlingPrior): ∃ D:ℝ,0<D ∧ ∃ N:ℕ,∀ k≥N, (k.factorial:ℝ)≤D*(k:ℝ)*(k:ℝ)^k*Real.exp (-(k:ℝ)):=by
  have H:=h.eventually (Iio_mem_nhds (show (1:ℝ)<2 by norm_num))
  obtain ⟨N,hN⟩:=eventually_atTop.mp H
  let D:=2*Real.sqrt (2*Real.pi)
  refine ⟨D,by unfold D;positivity,N+1,?_⟩
  intro k hk
  have hkpos:0<k:=by omega
  have hk1:1≤(k:ℝ):=by exact_mod_cast hkpos
  have hs:Real.sqrt (k:ℝ)≤k:=by
    apply (Real.sqrt_le_iff).mpr; exact ⟨by positivity,by nlinarith⟩
  rw [stirling_eq hkpos,Real.sqrt_mul (by positivity : 0≤2*Real.pi)]
  have he:stirlingRatio k<2:=hN k (by omega)
  have hnn:0≤stirlingRatio k:=by unfold stirlingRatio; positivity
  have h1:stirlingRatio k*(Real.sqrt (2*Real.pi)*Real.sqrt (k:ℝ))≤D*k:=by
    unfold D; have hh:=mul_le_mul he.le hs (Real.sqrt_nonneg _) (by norm_num : (0:ℝ)≤2)
    nlinarith [mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg (2*Real.pi))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (Real.exp_pos _).le

lemma lam_tendsto : Tendsto lam atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
lemma lam_eventually_pos : ∀ᶠ x:ℕ in atTop,0<lam x:=lam_tendsto.eventually (eventually_gt_atTop 0)

-- Max Poisson term at floor(l), with possible neighboring tie when l is an integer.
lemma pois_le_floor {l:ℝ} (hl:0<l) (k:ℕ):pois l k≤pois l ⌊l⌋₊:=by
  have hf: (⌊l⌋₊:ℝ)≤l:=Nat.floor_le hl.le
  have hf':l<(⌊l⌋₊:ℝ)+1:=Nat.lt_floor_add_one l
  have hbefore (i:ℕ) (hi:i<⌊l⌋₊):pois l i≤pois l (i+1):=by
    rw [pois_succ hl]
    have hle:(i:ℝ)+1≤l:=(by exact_mod_cast Nat.succ_le_of_lt hi : (i:ℝ)+1≤(⌊l⌋₊:ℝ)).trans hf
    exact le_mul_of_one_le_left (pois_pos hl i).le ((one_le_div (by positivity)).mpr hle)
  have hafter (i:ℕ) (hi: ⌊l⌋₊ ≤ i):pois l (i+1)≤pois l i:=by
    rw [pois_succ hl]
    have hle:l≤(i:ℝ)+1:=hf'.le.trans (by exact_mod_cast Nat.succ_le_succ hi)
    exact mul_le_of_le_one_left (pois_pos hl i).le ((div_le_one (by positivity)).mpr hle)
  have hm (a b:ℕ) (hab:a≤b) (hb:b≤⌊l⌋₊):pois l a≤pois l b:=by
    induction hab with
    | refl=>exact le_rfl
    | @step b hab ih=>exact (ih (by omega)).trans (hbefore b (by omega))
  have ha (a b:ℕ) (hab:a≤b) (hh:⌊l⌋₊ ≤ a):pois l b≤pois l a:=by
    induction hab with
    | refl=>exact le_rfl
    | @step b hab ih=>exact (hafter b (hh.trans hab)).trans ih
  rcases le_total k ⌊l⌋₊ with h|h
  · exact hm k ⌊l⌋₊ h le_rfl
  · exact ha ⌊l⌋₊ k h le_rfl

-- Exact logarithmic penalty for the central term. No Taylor remainder is
-- needed: log u ≤ u−1 and log u ≥ 1−1/u give a squeeze.
lemma poisson_exponent {l:ℝ} (hl:0<l) {k:ℕ} (hk:0<k) :
  -(l-(k:ℝ))^2/l≤(k:ℝ)-l+(k:ℝ)*Real.log (l/(k:ℝ)) ∧ (k:ℝ)-l+(k:ℝ)*Real.log (l/(k:ℝ))≤0:=by
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  have h1:=Real.log_le_sub_one_of_pos (div_pos hl hkR)
  have h2:=Real.log_le_sub_one_of_pos (div_pos hkR hl)
  have hlog:Real.log ((k:ℝ)/l)=-Real.log (l/(k:ℝ)):=by rw [Real.log_div hkR.ne' hl.ne',Real.log_div hl.ne' hkR.ne']; ring
  rw [hlog] at h2
  constructor
  · have H:=mul_le_mul_of_nonneg_left h2 hkR.le
    -- keep denominators explicit for the elementary algebra
    field_simp [hl.ne'] at H ⊢; nlinarith
  · have H:=mul_le_mul_of_nonneg_left h1 hkR.le; field_simp [hkR.ne'] at H; nlinarith

-- Central Poisson asymptotic along any integer sequence within bounded
-- distance of the growing real parameter.
theorem central_poisson (h:StirlingPrior) {L:ℕ→ℝ} {k:ℕ→ℕ} (hL:Tendsto L atTop atTop) {D:ℝ}
    (hoff:∀ᶠ n in atTop,|(k n:ℝ)-L n|≤D) :
    Tendsto (fun n:ℕ=>Real.sqrt (2*Real.pi*L n)*pois (L n) (k n)) atTop (𝓝 1) := by
  have hLpos:∀ᶠ n in atTop,0<L n:=hL.eventually (eventually_gt_atTop 0)
  have hkTop:Tendsto k atTop atTop:=by
    apply tendsto_atTop.2; intro b
    filter_upwards [hoff,hL.eventually (eventually_ge_atTop ((b:ℝ)+D))] with n hn hm
    have H:= (abs_le.mp hn).1
    exact_mod_cast (show (b:ℝ)≤k n by linarith)
  have hkpos:∀ᶠ n in atTop,0<k n:=hkTop.eventually (eventually_gt_atTop 0)
  have hratio:Tendsto (fun n:ℕ=>(k n:ℝ)/L n) atTop (𝓝 1):=by
    have H:Tendsto (fun n:ℕ=>((k n:ℝ)-L n)/L n) atTop (𝓝 0):=by
      have HX:Tendsto (fun n:ℕ=>D*(L n)⁻¹) atTop (𝓝 0):=by simpa [Function.comp_def,Pi.mul_apply] using (tendsto_const_nhds (x:=D)).mul (tendsto_inv_atTop_zero.comp hL)
      apply squeeze_zero_norm' _ HX
      filter_upwards [hoff,hLpos] with n hn hp
      rw [Real.norm_eq_abs,abs_div,abs_of_pos hp,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hn (inv_nonneg.mpr hp.le)
    have HH:Tendsto (fun n:ℕ=>1+((k n:ℝ)-L n)/L n) atTop (𝓝 1):=by simpa using H.const_add 1
    apply HH.congr' _
    filter_upwards [hLpos] with n hn
    field_simp [hn.ne'] <;> ring
  have he:Tendsto (fun n:ℕ=>(k n:ℝ)-L n+(k n:ℝ)*Real.log (L n/(k n:ℝ))) atTop (𝓝 0):=by
    have H:Tendsto (fun n:ℕ=>-(D^2)*(L n)⁻¹) atTop (𝓝 0):=by simpa [Function.comp_def,Pi.mul_apply] using ((tendsto_const_nhds (x:=-(D^2))).mul (tendsto_inv_atTop_zero.comp hL))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' H tendsto_const_nhds ?_ ?_
    · filter_upwards [hoff,hLpos,hkpos] with n hf hl hk
      have H1: (L n-(k n:ℝ))^2≤D^2:=by
        have ha:|(L n-(k n:ℝ))|≤D:=by rwa [abs_sub_comm]
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
      have H2:-(D^2)*(L n)⁻¹≤-(L n-(k n:ℝ))^2/L n:=by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (neg_le_neg H1) (inv_nonneg.mpr hl.le)
      exact H2.trans (poisson_exponent hl hk).1
    · filter_upwards [hLpos,hkpos] with n hl hk; exact (poisson_exponent hl hk).2
  have hexp:Tendsto (fun n:ℕ=>Real.exp ((k n:ℝ)-L n+(k n:ℝ)*Real.log (L n/(k n:ℝ)))) atTop (𝓝 1):=by simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp he
  have hst:Tendsto (fun n:ℕ=>stirlingRatio (k n)) atTop (𝓝 1):=h.comp hkTop
  have hsr:Tendsto (fun n:ℕ=>Real.sqrt ((k n:ℝ)/L n)) atTop (𝓝 1):=by simpa only [Function.comp_def,Real.sqrt_one] using Real.continuous_sqrt.continuousAt.tendsto.comp hratio
  have H: Tendsto (fun n:ℕ=>Real.exp ((k n:ℝ)-L n+(k n:ℝ)*Real.log (L n/(k n:ℝ)))/(stirlingRatio (k n)*Real.sqrt ((k n:ℝ)/L n))) atTop (𝓝 1):=by
    have HH:=hexp.div (hst.mul hsr) (by norm_num : (1:ℝ)*1≠0)
    change Tendsto ((fun n:ℕ=>Real.exp ((k n:ℝ)-L n+(k n:ℝ)*Real.log (L n/(k n:ℝ))))/(fun n:ℕ=>stirlingRatio (k n)*Real.sqrt ((k n:ℝ)/L n))) atTop (𝓝 1)
    simpa only [one_mul,div_one,Pi.mul_apply] using HH
  apply H.congr' _
  filter_upwards [hLpos,hkpos] with n hl hk
  have hkR:0<(k n:ℝ):=by exact_mod_cast hk
  have heq:=stirling_eq hk
  have hS:((k n).factorial:ℝ) = stirlingRatio (k n)*Real.sqrt (2*Real.pi*(k n:ℝ))*(k n:ℝ)^(k n)*Real.exp (-(k n:ℝ)):=heq
  have HH:=poissonStirling hk hl hS
  unfold pois poch
  rw [←mul_div_assoc,HH]
  rw [Real.sqrt_mul (by positivity : 0≤2*Real.pi),Real.sqrt_mul (by positivity : 0≤2*Real.pi),Real.sqrt_div hkR.le]
  have hstpos:0<stirlingRatio (k n):=by unfold stirlingRatio; positivity
  field_simp [hstpos.ne',(Real.sqrt_pos.mpr hl).ne',(Real.sqrt_pos.mpr hkR).ne',(Real.sqrt_pos.mpr (by positivity : 0<2*Real.pi)).ne'] <;> ring
end DivisorMode
