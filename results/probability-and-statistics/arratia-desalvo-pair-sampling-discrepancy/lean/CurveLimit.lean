import Curves
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology
namespace PairSampling

lemma loss_lower_slope {t z:ℝ} (ht:0<t) (hz:0≤z) : lossSlope t z*z≤loss t z := by
  rcases hz.eq_or_lt with h|h
  · subst z; simp
  obtain ⟨d,hd,he⟩:=exists_deriv_eq_slope (loss t) h (loss_continuous t ht.le).continuousOn
    (fun x hx=>(loss_deriv ht.le hx.1).differentiableAt.differentiableWithinAt)
  rw [(loss_deriv ht.le hd.1).deriv,loss_zero,sub_zero,sub_zero] at he
  have H:=slope_strict_anti ht hd.1.le hd.2
  rw [he] at H
  exact ((lt_div_iff₀ h).mp H).le
lemma equal_loss_limit {a t:ℝ} (ha:0<a) (ht:0<t) :
    Tendsto (fun n:ℕ=>(n+1:ℕ)*loss t (a/(n+1:ℕ))) atTop (𝓝 (t^2*a/2)) := by
  have hn : Tendsto (fun n:ℕ=>((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 (fun b=>(eventually_ge_atTop b).mono (fun n hn=>by omega)))
  have hz : Tendsto (fun n:ℕ=>a/((n+1:ℕ):ℝ)) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hn).const_mul a
  have hs : Tendsto (fun n:ℕ=>lossSlope t (a/(n+1:ℕ))*a) atTop (𝓝 (t^2*a/2)) := by
    have H := (Real.continuous_sqrt.continuousAt.tendsto.comp hz)
    have H' := (((((H.const_mul t).const_add 1).const_mul 2).inv₀ (by norm_num : (2*(1+t*Real.sqrt 0):ℝ)≠0)).const_mul (t^2)).mul_const a
    simpa [lossSlope,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using H'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hs tendsto_const_nhds
  · exact Eventually.of_forall (fun n=>by
      have H:=mul_le_mul_of_nonneg_left (loss_lower_slope ht (show 0≤a/(n+1:ℕ) by positivity)) (show (0:ℝ)≤(n+1:ℕ) by positivity)
      have he:((n+1:ℕ):ℝ)*(a/(n+1:ℕ))=a:=by field_simp
      calc
        _=((n+1:ℕ):ℝ)*(lossSlope t (a/(n+1:ℕ))*(a/(n+1:ℕ))):=by rw [←mul_left_comm,he]
        _≤_:=H)
  · exact Eventually.of_forall (fun n=>by
      have H:=mul_le_mul_of_nonneg_left (loss_dust ht (show 0≤a/(n+1:ℕ) by positivity)) (show (0:ℝ)≤(n+1:ℕ) by positivity)
      have he:((n+1:ℕ):ℝ)*(t^2*(a/(n+1:ℕ))/2)=t^2*a/2:=by field_simp <;> ring
      rwa [he] at H)
lemma equal_surv_limit {a:ℝ} (ha:0<a) (t:ℝ) :
    Tendsto (fun n:ℕ=>equalSurv (n+1) a t) atTop (𝓝 (dustSurv a t)) := by
  by_cases ht:0<t
  · simp only [equalSurv,dustSurv,if_pos ht]
    have H:=(Real.continuous_exp.continuousAt.tendsto.comp (equal_loss_limit ha ht).neg)
    simpa only [Function.comp_def,neg_mul,neg_div] using H
  · simp [equalSurv,dustSurv,ht]
lemma equal_surv_strict {a:ℝ} (ha:0<a) {n k:ℕ} (hn:0<n) (hnk:n<k) {t:ℝ} (ht:0<t) :
    equalSurv k a t<equalSurv n a t := by
  have hnR : 0<(n:ℝ):=by exact_mod_cast hn
  have hkR : 0<(k:ℝ):=by exact_mod_cast hn.trans hnk
  have hl : a/(k:ℝ)<a/(n:ℝ):=div_lt_div_of_pos_left ha hnR (by exact_mod_cast hnk)
  have H := loss_chord_strict ht (div_pos ha hkR) hl
  have he:(a/(k:ℝ))/(a/(n:ℝ))=(n:ℝ)/k:=by field_simp
  rw [he] at H
  have H' := mul_lt_mul_of_pos_left H hkR
  rw [show (k:ℝ)*((n:ℝ)/k*loss t (a/n))=(n:ℝ)*loss t (a/n) by field_simp] at H'
  rw [equalSurv,equalSurv,if_pos ht,if_pos ht]; exact Real.exp_lt_exp.mpr (by linarith)

def scaledCurve (c:ℝ) (n:ℕ) : ℝ := finiteRaw (n+1) (c*Real.sqrt (n+1:ℕ))
lemma normalized_ab {c:ℝ} (hc:0<c) :
    let a:=1/(1+c^2); let b:=c^2/(1+c^2)
    0<a ∧ 0<b ∧ a+b=1 ∧ Real.sqrt b/Real.sqrt a=c ∧
      ∀ n:ℕ,0<n → Real.sqrt b/Real.sqrt (a/n)=c*Real.sqrt n := by
  dsimp only
  have hp:0<1+c^2:=by positivity
  have hs:0<Real.sqrt (1+c^2):=Real.sqrt_pos.mpr hp
  refine ⟨by positivity,by positivity,by field_simp,?_,?_⟩
  · rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_div zero_le_one,Real.sqrt_sq hc.le,Real.sqrt_one]; field_simp [hs.ne']
  · intro n hn
    have hnR:0<(n:ℝ):=by exact_mod_cast hn
    rw [Real.sqrt_div (by positivity : 0≤1/(1+c^2)),Real.sqrt_div (sq_nonneg _),Real.sqrt_div zero_le_one,Real.sqrt_sq hc.le,Real.sqrt_one]
    field_simp [hs.ne',(Real.sqrt_pos.mpr hnR).ne']
lemma scaledCurve_repr {c:ℝ} (hc:0<c) {G:TimeLaw}
    (hG:GammaSpec (Real.sqrt (c^2/(1+c^2))) G) (n:ℕ) :
    scaledCurve c n=c^2/(1+c^2)-expectation G (equalSurv (n+1) (1/(1+c^2))) := by
  obtain ⟨ha,hb,hab,he,hn⟩:=normalized_ab hc
  unfold scaledCurve
  rw [finiteWin_scale ha hb (by omega : 0<n+1) hG,hn (n+1) (by omega),finiteRaw,←hn (n+1) (by omega),finite_mass_formula ha hb hab (by omega)]
lemma dust_repr {c:ℝ} (hc:0<c) {G:TimeLaw} (hG:GammaSpec (Real.sqrt (c^2/(1+c^2))) G) :
    dustRaw c=c^2/(1+c^2)-expectation G (dustSurv (1/(1+c^2))) := by
  obtain ⟨ha,hb,hab,he,_⟩:=normalized_ab hc
  rw [dustWin_scale ha hb hG,he]; rfl
lemma scaledCurve_limit (gamma:GammaPrior) {c:ℝ} (hc:0<c) : Tendsto (scaledCurve c) atTop (𝓝 (dustRaw c)) := by
  obtain ⟨G,hG⟩:=gamma (Real.sqrt (c^2/(1+c^2))) (by positivity)
  let a:=1/(1+c^2)
  have ha:0<a:=by dsimp [a]; positivity
  have H : Tendsto (fun n:ℕ=>expectation G (equalSurv (n+1) a)) atTop (𝓝 (expectation G (dustSurv a))) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>1)
    · intro n; exact (equalSurv_measurable (n+1) a).aestronglyMeasurable
    · exact integrable_const _
    · intro n; exact Eventually.of_forall (fun t=>by rw [Real.norm_eq_abs,abs_of_nonneg (equalSurv_bounds _ _ _).1]; exact (equalSurv_bounds _ _ _).2)
    · exact Eventually.of_forall (equal_surv_limit ha)
  have H':=H.const_sub (c^2/(1+c^2))
  rw [←dust_repr hc hG] at H'
  exact H'.congr (fun n=>(scaledCurve_repr hc hG n).symm)
lemma scaledCurve_strictMono (gamma:GammaPrior) {c:ℝ} (hc:0<c) : StrictMono (scaledCurve c) := by
  obtain ⟨G,hG⟩:=gamma (Real.sqrt (c^2/(1+c^2))) (by positivity)
  let a:=1/(1+c^2)
  have ha:0<a:=by dsimp [a]; positivity
  intro n k hnk
  rw [scaledCurve_repr hc hG n,scaledCurve_repr hc hG k]
  have H:=expect_lt G (equalSurv_measurable (k+1) a) (equalSurv_measurable (n+1) a) (equalSurv_bounds (k+1) a) (equalSurv_bounds (n+1) a)
    (fun t ht=>equal_surv_strict ha (by omega : 0<n+1) (by omega : n+1<k+1) ht)
  linarith
lemma scaledCurve_le_dust (gamma:GammaPrior) {c:ℝ} (hc:0<c) (n:ℕ) : scaledCurve c n≤dustRaw c :=
  ge_of_tendsto (scaledCurve_limit gamma hc) ((eventually_ge_atTop n).mono (fun k hk=>(scaledCurve_strictMono gamma hc).monotone hk))
end PairSampling
