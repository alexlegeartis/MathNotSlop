import ScalarFormula
import Peak

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology
namespace PairSampling

-- Shared prefactor and logarithmic derivative. Finite n: (k,N,a)=(n,n,1);
-- diffuse limit: (k,N,a)=(1,1,0).
def pref (k N a r:ℝ) : ℝ := k*r^2*(r-a)/(r^2+N)
def logSlope (N a r:ℝ) : ℝ := 1/(r-a)+2*N/(r*(r^2+N))
def logSlopeDeriv (N a r:ℝ) : ℝ := -(1/(r-a))^2-2*(N/(r*(r^2+N)))^2*(1+3*r^2/N)
lemma pref_pos {k N a r:ℝ} (hk:0<k) (hN:0<N) (ha:0≤a) (hr:a<r) : 0<pref k N a r := by unfold pref; have hr0:=ha.trans_lt hr; exact div_pos (mul_pos (mul_pos hk (sq_pos_of_pos hr0)) (sub_pos.mpr hr)) (by positivity)
lemma logSlope_pos {N a r:ℝ} (hN:0<N) (ha:0≤a) (hr:a<r) : 0<logSlope N a r:=by unfold logSlope; have hr0:=ha.trans_lt hr; positivity
lemma pref_deriv {k N a r:ℝ} (hN:0<N) (ha:0≤a) (hr:a<r) : HasDerivAt (pref k N a) (pref k N a r*logSlope N a r) r := by
  have hr0:=ha.trans_lt hr
  have hp:0<r^2+N:=by positivity
  have H := (((((hasDerivAt_id r).pow 2).const_mul k).mul ((hasDerivAt_id r).sub_const a))).div (((hasDerivAt_id r).pow 2).add_const N) hp.ne'
  simp only [Pi.pow_apply,Pi.mul_apply,id_eq,mul_one] at H
  have he : pref k N a r*logSlope N a r = ((k*(2*r^(2-1))*(r-a)+k*r^2*1)*(r^2+N)-k*r^2*(r-a)*(2*r^(2-1)))/(r^2+N)^2 := by
    unfold pref logSlope; field_simp [hp.ne',hr0.ne',sub_ne_zero.mpr hr.ne'] <;> ring
  rw [he,show pref k N a=((fun y:ℝ=>k*y^2)*(fun x=>x-a))/(fun x=>x^2+N) from rfl]; simpa using H
lemma logSlope_deriv {N a r:ℝ} (hN:0<N) (ha:0≤a) (hr:a<r) : HasDerivAt (logSlope N a) (logSlopeDeriv N a r) r := by
  have hr0:=ha.trans_lt hr
  have hp:0<r^2+N:=by positivity
  have H1 := (hasDerivAt_const r (1:ℝ)).div ((hasDerivAt_id r).sub_const a) (sub_ne_zero.mpr hr.ne')
  have H2 := (hasDerivAt_const r (2*N)).div ((hasDerivAt_id r).mul (((hasDerivAt_id r).pow 2).add_const N)) (mul_ne_zero hr0.ne' hp.ne')
  have H:=H1.add H2
  simp only [id_eq,mul_one,zero_mul,Pi.pow_apply,Pi.mul_apply] at H
  have he : logSlopeDeriv N a r=(0*(r-a)-1*1)/(r-a)^2+(0*(r*(r^2+N))-(2*N)*((r^2+N)*1+r*(2*r^(2-1))))/(r*(r^2+N))^2 := by
    unfold logSlopeDeriv; field_simp [hr0.ne',hp.ne',sub_ne_zero.mpr hr.ne',hN.ne'] <;> ring
  rw [he,show logSlope N a=((fun x:ℝ=>1)/(fun x=>x-a))+(fun x=>2*N)/(id*(fun x=>x^2+N)) from rfl]; simpa only [zero_mul,one_mul,mul_one,Nat.cast_ofNat] using H
lemma logSlope_strict {N a r:ℝ} (hN:0<N) (ha:0≤a) (hr:a<r) :
    logSlopeDeriv N a r< -(logSlope N a r)^2/3 := by
  let u:=1/(r-a); let v:=N/(r*(r^2+N))
  have hr0:=ha.trans_lt hr
  have hu:0<u:=by dsimp [u]; positivity
  have hv:0<v:=by dsimp [v]; positivity
  have H : 0<2*v^2*(3*r^2/N):=by positivity
  rw [show logSlope N a r=u+2*v from by unfold logSlope u v; ring]
  change -u^2-2*v^2*(1+3*r^2/N)< -(u+2*v)^2/3
  nlinarith [sq_nonneg (u-v)]

-- Common large-parameter bound, with an explicit finite constant K=∫t²e^-t.
def expMomentConst : ℝ := ∫ t in Ioi (0:ℝ),t^2*Real.exp (-t)
lemma expMomentConst_nonneg : 0≤expMomentConst := by
  unfold expMomentConst; apply setIntegral_nonneg measurableSet_Ioi; intro t ht; positivity
lemma moment_upper (B:Base) {r:ℝ} (hr:0<r) : moment B 2 r≤expMomentConst/r^3 := by
  have H := integral_mono_ae (moment_int B 2 hr) (expPow_int 2 hr) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0<t at ht; unfold momentFn
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg t) (B.le_one t ht.le)) (Real.exp_pos _).le)
  have Hsc := integral_comp_mul_left_Ioi' (fun t:ℝ=>t^2*Real.exp (-t)) 0 hr
  simp only [mul_zero,smul_eq_mul] at Hsc
  have he : (∫ t in Ioi (0:ℝ), (r*t)^2*Real.exp (-(r*t))) = r^2*(∫ t in Ioi (0:ℝ),t^2*Real.exp (-r*t)) := by
    rw [←integral_const_mul]; apply integral_congr_ae; exact Eventually.of_forall (fun t=>by ring)
  rw [he] at Hsc
  unfold expMomentConst
  have he' : (∫ t in Ioi (0:ℝ),t^2*Real.exp (-r*t))=(∫ t in Ioi (0:ℝ),t^2*Real.exp (-t))/r^3  := by
    apply (eq_div_iff (pow_ne_zero _ hr.ne')).mpr
    calc
      _=r*(r^2*(∫ t in Ioi (0:ℝ),t^2*Real.exp (-r*t))):=by ring
      _=_:=Hsc
  exact H.trans_eq he'
lemma pref_linear_upper {k N a r:ℝ} (hk:0<k) (hN:0<N) (ha:0≤a) (hr:a<r) : pref k N a r≤k*r := by
  unfold pref; apply (div_le_iff₀ (by positivity)).mpr
  have hr0:=ha.trans_lt hr
  nlinarith [mul_nonneg (show 0≤k*r^2 by positivity) ha,mul_nonneg (show 0≤k*r by positivity) hN.le]
lemma objective_atTop (B:Base) {k N a:ℝ} (hk:0<k) (hN:0<N) (ha:0≤a) :
    Tendsto (objective (pref k N a) B) atTop (𝓝 0) := by
  have Hhi : Tendsto (fun r:ℝ=>k*expMomentConst*(r⁻¹)^2) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.pow 2).const_mul (k*expMomentConst)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Hhi
  · filter_upwards [eventually_gt_atTop a] with r hr
    exact (mul_pos (pref_pos hk hN ha hr) (moment_pos B 2 (ha.trans_lt hr))).le
  · filter_upwards [eventually_gt_atTop a] with r hr
    have hr0:=ha.trans_lt hr
    have H := mul_le_mul (pref_linear_upper hk hN ha hr) (moment_upper B hr0) (moment_pos B 2 hr0).le (by positivity)
    have he : k*r*(expMomentConst/r^3)=k*expMomentConst*(r⁻¹)^2:=by field_simp [hr0.ne']
    rw [he] at H; exact H

lemma finite_objective_eq (n:ℕ) (hn:0<n) {r:ℝ} (hr:0<r) :
    finiteRaw n r=objective (pref n n 1) (finiteBase n hn) r := by rw [finite_raw_formula n hn hr]; rfl
lemma dust_objective_eq {r:ℝ} (hr:0<r) : dustRaw r=objective (pref 1 1 0) dustBase r := by
  rw [dust_raw_formula hr]; unfold objective pref dustPref; ring_nf
lemma finite_objective_at_one (n:ℕ) (hn:0<n) : Tendsto (objective (pref n n 1) (finiteBase n hn)) (𝓝[>] (1:ℝ)) (𝓝 0) := by
  have hP : ContinuousAt (pref n n 1) (1:ℝ) := by unfold pref; fun_prop (discharger:=positivity)
  have H:=hP.tendsto.mul ((moment_deriv (finiteBase n hn) 2 (show (0:ℝ)<1 by norm_num)).continuousAt.tendsto)
  have he:pref n n 1 1=0:=by simp [pref]
  rw [he,zero_mul] at H
  exact H.mono_left nhdsWithin_le_nhds
lemma dust_moment_zero_int : IntegrableOn (momentFn dustBase 2 0) (Ioi 0) := by
  have H := integrableOn_rpow_mul_exp_neg_mul_sq (b:=(1:ℝ)/2) (by norm_num) (s:=2) (by norm_num)
  have he : momentFn dustBase 2 0=(fun t:ℝ=>t^2*Real.exp (-(1/2:ℝ)*t^2)):=by
    funext t; change t^2*Real.exp (-t^2/2)*Real.exp (-0*t)=t^2*Real.exp (-(1/2:ℝ)*t^2)
    rw [neg_zero,zero_mul,Real.exp_zero,mul_one]; congr 2; ring
  rw [he]; simpa only [Real.rpow_two] using H
lemma dust_at_zero : Tendsto (objective (pref 1 1 0) dustBase) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hP : ContinuousAt (pref 1 1 0) (0:ℝ) := by unfold pref; fun_prop (discharger:=positivity)
  have H := hP.tendsto.mul_const (moment dustBase 2 0)
  rw [show pref 1 1 0 0=0 by simp [pref],zero_mul] at H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (H.mono_left nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    change 0<r at hr; exact (mul_pos (pref_pos (by norm_num) (by norm_num) le_rfl hr) (moment_pos dustBase 2 hr)).le
  · filter_upwards [self_mem_nhdsWithin] with r hr
    change 0<r at hr
    apply mul_le_mul_of_nonneg_left _ (pref_pos (by norm_num) (by norm_num) le_rfl hr).le
    apply integral_mono_ae (moment_int dustBase 2 hr) dust_moment_zero_int
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0<t at ht
    unfold momentFn; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hr.le ht.le])) (mul_nonneg (sq_nonneg t) (dustBase.pos t ht.le).le)

-- Exact scalar maximizers of the original curves (not just some critical
-- points). Strict unimodality is retained as a companion.
theorem finite_unique (n:ℕ) (hn:0<n) :
    ∃ r:ℝ,1<r ∧ (∀ s,1<s → finiteRaw n s≤finiteRaw n r) ∧
      (∀ s,1<s → finiteRaw n s=finiteRaw n r → s=r) ∧
      StrictMonoOn (finiteRaw n) (Ioo 1 r) ∧ StrictAntiOn (finiteRaw n) (Ioi r) := by
  have hnR : 0<(n:ℝ):=by exact_mod_cast hn
  obtain ⟨r,hr,hmax,hu,hl,hh⟩:=unique_peak (finiteBase n hn) (pref n n 1) (logSlope n 1) (logSlopeDeriv n 1)
    (by norm_num) (fun r hr=>pref_pos hnR hnR (by norm_num) hr)
    (fun r hr=>pref_deriv hnR (by norm_num) hr) (fun r hr=>logSlope_pos hnR (by norm_num) hr)
    (fun r hr=>logSlope_deriv hnR (by norm_num) hr) (fun r hr=>logSlope_strict hnR (by norm_num) hr)
    (finite_objective_at_one n hn) (objective_atTop (finiteBase n hn) hnR hnR (by norm_num))
  refine ⟨r,hr,?_,?_,?_,?_⟩
  · intro s hs; rw [finite_objective_eq n hn (by linarith : 0<s),finite_objective_eq n hn (by linarith : 0<r)]; exact hmax s hs
  · intro s hs; rw [finite_objective_eq n hn (by linarith : 0<s),finite_objective_eq n hn (by linarith : 0<r)]; exact hu s hs
  · intro s hs t ht hst; rw [finite_objective_eq n hn (by linarith [hs.1] : 0<s),finite_objective_eq n hn (by linarith [ht.1] : 0<t)]; exact hl hs ht hst
  · intro s hs t ht hst; rw [finite_objective_eq n hn ((lt_trans (by norm_num : (0:ℝ)<1) (hr.trans hs))),finite_objective_eq n hn ((lt_trans (by norm_num : (0:ℝ)<1) (hr.trans ht)))]; exact hh hs ht hst
theorem dust_unique : ∃ c:ℝ,0<c ∧ (∀ d,0<d → dustRaw d≤dustRaw c) ∧
    (∀ d,0<d → dustRaw d=dustRaw c → d=c) ∧ StrictMonoOn dustRaw (Ioo 0 c) ∧ StrictAntiOn dustRaw (Ioi c) := by
  obtain ⟨r,hr,hmax,hu,hl,hh⟩:=unique_peak dustBase (pref 1 1 0) (logSlope 1 0) (logSlopeDeriv 1 0)
    le_rfl (fun r hr=>pref_pos (by norm_num) (by norm_num) le_rfl hr)
    (fun r hr=>pref_deriv (by norm_num) le_rfl hr) (fun r hr=>logSlope_pos (by norm_num) le_rfl hr)
    (fun r hr=>logSlope_deriv (by norm_num) le_rfl hr) (fun r hr=>logSlope_strict (by norm_num) le_rfl hr)
    dust_at_zero (objective_atTop dustBase (by norm_num) (by norm_num) le_rfl)
  refine ⟨r,hr,?_,?_,?_,?_⟩
  · intro s hs; rw [dust_objective_eq hs,dust_objective_eq hr]; exact hmax s hs
  · intro s hs; rw [dust_objective_eq hs,dust_objective_eq hr]; exact hu s hs
  · intro s hs t ht hst; rw [dust_objective_eq hs.1,dust_objective_eq ht.1]; exact hl hs ht hst
  · intro s hs t ht hst; rw [dust_objective_eq (hr.trans hs),dust_objective_eq (hr.trans ht)]; exact hh hs ht hst
end PairSampling
