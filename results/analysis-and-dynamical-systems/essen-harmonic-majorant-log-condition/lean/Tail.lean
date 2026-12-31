import Core
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Essen

def baseTail (q t:ℝ) : ℝ := t⁻¹*(Real.log t)^(-q)
def growth (p t:ℝ) : ℝ := t/(Real.log t)^p
def Phi (u:ℝ) : ℝ := |u| *max (Real.log |u|) 0
def cauchy (R t:ℝ) : ℝ := R/(Real.pi*(R^2+t^2))

lemma baseTail_eq {q t:ℝ} (ht:1<t) : baseTail q t=1/(t*(Real.log t)^q) := by
  unfold baseTail
  rw [Real.rpow_neg (Real.log_pos ht).le]
  simp [div_eq_mul_inv,mul_inv_rev,mul_comm]
lemma baseTail_nonneg (q t:ℝ) (ht:1<t) : 0 ≤ baseTail q t := by
  rw [baseTail_eq ht]; positivity [Real.log_pos ht]
lemma growth_pos (p t:ℝ) (ht:1<t):0<growth p t:=by unfold growth; positivity [Real.log_pos ht]
lemma Phi_nonneg (u:ℝ) : 0 ≤ Phi u := mul_nonneg (abs_nonneg _) (le_max_right _ _)
lemma Phi_abs (u:ℝ) : Phi |u|=Phi u := by simp [Phi]
lemma Phi_of_abs_ge_one {u:ℝ} (hu:1 ≤ |u|) : Phi u=|u| *Real.log |u| := by
  unfold Phi; rw [max_eq_left (Real.log_nonneg hu)]
lemma cauchy_nonneg {R t:ℝ} (hR:0 ≤ R) : 0 ≤ cauchy R t := by unfold cauchy; positivity

/-- Exact full logarithmic threshold, from the checked change of variables
v=log t and the ordinary real power-integral theorem on a positive tail. -/
theorem baseTail_integrable_iff (q c:ℝ) (hc:1<c) :
    IntegrableOn (baseTail q) (Ioi c) ↔ 1<q := by
  have he := integrableOn_comp_log_Ioi (fun x:ℝ=>x^(-q)) (a:=c) (by linarith)
  have hf:=integrableOn_Ioi_rpow_iff (s:=-q) (t:=Real.log c) (Real.log_pos hc)
  change IntegrableOn (fun t:ℝ=>t⁻¹*(Real.log t)^(-q)) (Ioi c) ↔ 1<q
  exact (show IntegrableOn (fun t:ℝ=>t⁻¹*(Real.log t)^(-q)) (Ioi c) ↔
    IntegrableOn (fun x:ℝ=>x^(-q)) (Ioi (Real.log c)) from he).trans
      (hf.trans (show -q < -1 ↔ 1<q from ⟨by intro hh; linarith,by intro hh; linarith⟩))

theorem baseTail_integral {q c:ℝ} (hq:1<q) (hc:1<c) :
    ∫ t in Ioi c,baseTail q t = (Real.log c)^(1-q)/(q-1) := by
  have he:=integral_comp_log_Ioi (fun x:ℝ=>x^(-q)) (a:=c) (by linarith)
  have hp:=integral_Ioi_rpow_of_lt (a:=-q) (c:=Real.log c) (by linarith) (Real.log_pos hc)
  calc
    _ = ∫ t in Ioi (Real.log c),t^(-q) := by simpa [baseTail,smul_eq_mul] using he
    _ = _ := by rw [hp,show -q+1=1-q by ring,neg_div,←div_neg,show -(1-q)=q-1 by ring]

lemma growth_tendsto (p:ℝ) (hp:0<p) : Tendsto (growth p) atTop atTop := by
  have h1:=isLittleO_log_rpow_rpow_atTop (s:=1) p (by norm_num)
  have ht : Tendsto (fun t:ℝ=>(Real.log t)^p/t) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using h1.tendsto_div_nhds_zero
  have ht': Tendsto (fun t:ℝ=>(Real.log t)^p/t) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,by
      filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
      exact div_pos (Real.rpow_pos_of_pos (Real.log_pos ht) _) (by linarith)⟩
  have hi:=tendsto_inv_nhdsGT_zero.comp ht'
  refine hi.congr' ?_
  filter_upwards with t
  simp [growth,inv_div]

/-- The logarithm of c t/(log t)^p is bounded below by half log t for
all sufficiently large t. This is the elementary log-log vs log
asymptotic, proved from log=o(identity). -/
lemma lower_log_growth (p c:ℝ) (hp:0<p) (hc:0<c) :
    ∀ᶠ t:ℝ in atTop,1<t ∧ 1 ≤ c*growth p t ∧
      (1/2:ℝ)*Real.log t ≤ Real.log (c*growth p t) := by
  have hlo:=Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop
  have hb:= (Asymptotics.IsLittleO.bound hlo (c:=(1/(4*p))) (by positivity))
  have hlog:=Real.tendsto_log_atTop.eventually_ge_atTop (max (4*|Real.log c|) 1)
  filter_upwards [eventually_gt_atTop (1:ℝ),hb,hlog] with t ht hb' hlog'
  have hL:0<Real.log t:=Real.log_pos ht
  have hg:=growth_pos p t ht
  change ‖Real.log (Real.log t)‖ ≤ 1/(4*p)*‖Real.log t‖ at hb'
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hL] at hb'
  have hm:p*Real.log (Real.log t) ≤ Real.log t/4:=by
    have h1:Real.log (Real.log t) ≤ (1/(4*p))*Real.log t:=(le_abs_self _).trans hb'
    have hh:=mul_le_mul_of_nonneg_left h1 hp.le
    have he:p*((1/(4*p))*Real.log t)=Real.log t/4:=by field_simp [hp.ne'] <;> ring
    linarith [he]
  have hconst: -Real.log c ≤ Real.log t/4:=by
    have h1:= (le_max_left (4*|Real.log c|) 1).trans hlog'
    linarith [neg_le_abs (Real.log c)]
  have he: Real.log (c*growth p t)=Real.log c+Real.log t-p*Real.log (Real.log t):=by
    rw [Real.log_mul hc.ne' hg.ne',growth,Real.log_div (by linarith :t≠0) (Real.rpow_pos_of_pos hL p).ne',Real.log_rpow hL]
    ring
  have hh:(1/2:ℝ)*Real.log t ≤ Real.log (c*growth p t):=by rw [he]; linarith
  refine ⟨ht,?_,hh⟩
  exact Real.log_nonneg_iff (mul_pos hc hg) |>.mp (by linarith)

lemma upper_log_growth (p:ℝ) (hp:0<p) :
    ∀ᶠ t:ℝ in atTop,1<t ∧ Real.log (growth p t) ≤ Real.log t := by
  have hlog:=Real.tendsto_log_atTop.eventually_ge_atTop 1
  filter_upwards [eventually_gt_atTop (1:ℝ),hlog] with t ht hl
  refine ⟨ht,?_⟩
  have hL:0<Real.log t:=Real.log_pos ht
  have hden:1 ≤ (Real.log t)^p:=Real.one_le_rpow hl hp.le
  apply Real.log_le_log (growth_pos p t ht)
  unfold growth
  exact div_le_self (by linarith) hden

/-- Explicit two-sided LlogL comparison. The constants can depend on the
family parameter p and the boundary lower coefficient c. -/
lemma weighted_comparison {p c:ℝ} (hp:0<p) (hc:0<c)
    (b:ℝ→ℝ) (hb:∀ᶠ t:ℝ in atTop, c*growth p t ≤ |b t| ∧ |b t| ≤ growth p t) :
    ∀ᶠ t:ℝ in atTop,
      (c/(4*Real.pi))*baseTail (p-1) t ≤ cauchy 1 t*Phi (b t) ∧
      cauchy 1 t*Phi (b t) ≤ (1/Real.pi)*baseTail (p-1) t := by
  filter_upwards [hb,lower_log_growth p c hp hc,upper_log_growth p hp] with t ht hlo hhi
  obtain ⟨h1,hmin,hloglo⟩:=hlo
  have hlogpos:0<Real.log t:=Real.log_pos h1
  have htpos:0<t:=by linarith
  have hmin':1 ≤ |b t| :=hmin.trans ht.1
  have hbpos:0 < |b t| :=by linarith
  rw [Phi_of_abs_ge_one hmin']
  have hlogb1:(1/2:ℝ)*Real.log t ≤ Real.log |b t| :=
    hloglo.trans (Real.log_le_log (mul_pos hc (growth_pos p t h1)) ht.1)
  have hlogb2:Real.log |b t| ≤ Real.log t:=
    (Real.log_le_log hbpos ht.2).trans hhi.2
  have hprod1:(c/2)*growth p t*Real.log t ≤ |b t| *Real.log |b t| :=by
    have hh:=mul_le_mul ht.1 hlogb1 (by positivity) hbpos.le
    calc
      _ = (c*growth p t)*((1/2:ℝ)*Real.log t):=by ring
      _  ≤  _ := hh
  have hprod2:|b t| *Real.log |b t| ≤ growth p t*Real.log t :=
    mul_le_mul ht.2 hlogb2 (Real.log_nonneg hmin') (growth_pos p t h1).le
  have hkernel1:1/(2*Real.pi*t^2) ≤ cauchy 1 t := by
    unfold cauchy
    rw [one_pow]
    apply (div_le_div_iff₀ (show 0<2*Real.pi*t^2 by positivity) (show 0<Real.pi*(1+t^2) by positivity)).mpr
    have hh:=mul_nonneg Real.pi_pos.le (show 0≤t^2-1 by nlinarith)
    nlinarith
  have hkernel2:cauchy 1 t ≤ 1/(Real.pi*t^2) := by
    unfold cauchy
    rw [one_pow]
    apply (div_le_div_iff₀ (show 0<Real.pi*(1+t^2) by positivity) (show 0<Real.pi*t^2 by positivity)).mpr
    nlinarith [Real.pi_pos]
  have htail: growth p t*Real.log t/(t^2)=baseTail (p-1) t:=by
    rw [growth,baseTail_eq h1,show Real.log t ^ (p-1)=Real.log t^p/Real.log t by
      rw [Real.rpow_sub hlogpos,Real.rpow_one]]
    field_simp [htpos.ne',hlogpos.ne',(Real.rpow_pos_of_pos hlogpos p).ne'] <;> ring
  constructor
  · have hh:=mul_le_mul hkernel1 hprod1 (by positivity [growth_pos p t h1,hlogpos])
      (cauchy_nonneg (t:=t) (by norm_num))
    calc
      _ = (1/(2*Real.pi*t^2))*((c/2)*growth p t*Real.log t):=by rw [←htail]; ring
      _  ≤  _:=hh
  · have hh:=mul_le_mul hkernel2 hprod2
      (mul_nonneg hbpos.le (Real.log_nonneg hmin')) (by positivity)
    calc
      _  ≤  _:=hh
      _ = _:=by rw [←htail]; ring

#print axioms baseTail_integrable_iff
#print axioms baseTail_integral
#print axioms weighted_comparison
end Essen
