import Conformal
import Tail
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.MeasureTheory.Function.LocallyIntegrable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
noncomputable section
open Complex Real Set Filter MeasureTheory
open scoped Topology
namespace Essen

lemma L_norm_log_w {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0  ≤  w.re) (hwpos:0<‖w‖) :
    Real.log ‖w‖  ≤  ‖L C w‖ := by
  have he:Real.log ‖w‖  ≤  (L C w).re:=by
    rw [L,Complex.log_re]
    exact Real.log_le_log hwpos (norm_shift_ge h hw)
  exact he.trans (Complex.re_le_norm _)

lemma L_norm_boundary_upper {p C:ℝ} (h:Good p C) {t:ℝ} (ht:1 < |t|)
    (hC:C  ≤  |t|) (hlog:Real.log 2+Real.pi/2  ≤  Real.log |t|) :
    ‖L C ((t:ℂ)*I)‖  ≤  2*Real.log |t| := by
  let w:ℂ:=(t:ℂ)*I
  have hw:0  ≤  w.re:=by simp [w,Complex.mul_re]
  have htpos:0 < |t| :=by linarith
  have hn:‖(C:ℂ)+w‖  ≤  2*|t| :=by
    have h1:=norm_add_le (C:ℂ) w
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (C_pos h)] at h1
    have h2:‖w‖=|t| :=by simp [w,Complex.norm_real,Real.norm_eq_abs]
    rw [h2] at h1
    linarith
  have hlog':(L C w).re  ≤  Real.log 2+Real.log |t| :=by
    unfold L
    rw [Complex.log_re,←Real.log_mul (by norm_num: (2:ℝ)≠0) htpos.ne']
    exact Real.log_le_log (norm_pos_iff.mpr (shifted_ne h hw)) hn
  have hsum:=Complex.norm_le_abs_re_add_abs_im (L C w)
  rw [abs_of_pos (L_pos h hw)] at hsum
  exact hsum.trans (by linarith [L_im_bound h hw])

lemma boundary_re_formula {p C:ℝ} (h:Good p C) (t:ℝ) :
    (boundary p C t).re= -t*(A p C ((t:ℂ)*I)).re := by
  unfold boundary G
  simp [Complex.mul_re,Complex.mul_im,Complex.sub_im,Complex.I_re,Complex.I_im]
  have hi:=G_one_im h
  unfold G at hi
  simpa using hi

lemma boundary_abs_formula {p C:ℝ} (h:Good p C) (t:ℝ) :
    |(boundary p C t).re|=|t| *(A p C ((t:ℂ)*I)).re := by
  have hw:0  ≤  ((t:ℂ)*I).re:=by simp [Complex.mul_re]
  have ha:0  ≤  (A p C ((t:ℂ)*I)).re:=(mul_nonneg (by norm_num) (norm_nonneg _)).trans
    (A_re_lower h hw)
  rw [boundary_re_formula h,abs_mul,abs_neg,abs_of_nonneg ha]

def coef (p:ℝ):ℝ := (3/4)/(2:ℝ)^p
lemma coef_pos (p:ℝ) : 0<coef p:=by unfold coef; positivity

/-- Actual two-sided logarithmic boundary growth with uniform positive
constants on both ends. Strong enough to determine the full LlogL endpoint. -/
theorem boundary_compare {p C:ℝ} (h:Good p C) {t:ℝ} (ht:1 < |t|)
    (hC:C  ≤  |t|) (hlog:Real.log 2+Real.pi/2  ≤  Real.log |t|) :
    coef p*growth p |t|  ≤  |(boundary p C t).re| ∧
      |(boundary p C t).re|  ≤  growth p |t| := by
  let w:ℂ:=(t:ℂ)*I
  have hw:0  ≤  w.re:=by simp [w,Complex.mul_re]
  have hnormw:‖w‖=|t| :=by simp [w,Complex.norm_real,Real.norm_eq_abs]
  have hLpos:=L_norm_pos h hw
  have hlogpos:0<Real.log |t| :=Real.log_pos ht
  have hlow:=L_norm_log_w h hw (by rw [hnormw]; linarith)
  rw [hnormw] at hlow
  have hup:=L_norm_boundary_upper h ht hC hlog
  have h1:(Real.log |t|)^p  ≤  ‖L C w‖^p:=Real.rpow_le_rpow hlogpos.le hlow (p_pos h).le
  have h2:‖L C w‖^p  ≤  (2*Real.log |t|)^p:=Real.rpow_le_rpow hLpos.le hup (p_pos h).le
  have h1':1/‖L C w‖^p  ≤  1/(Real.log |t|)^p:=one_div_le_one_div_of_le (Real.rpow_pos_of_pos hlogpos p) h1
  have h2':1/(2*Real.log |t|)^p  ≤  1/‖L C w‖^p:=
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos hLpos p) h2
  have hAn:=A_norm h hw
  have hAre:=A_re_lower h hw
  have hAup:=Complex.re_le_norm (A p C w)
  rw [boundary_abs_formula h]
  change coef p*growth p |t|  ≤  |t| *(A p C w).re ∧ |t| *(A p C w).re  ≤  growth p |t|
  constructor
  · have h3: (3/4:ℝ)*(1/(2*Real.log |t|)^p)  ≤  (A p C w).re:=
      (mul_le_mul_of_nonneg_left h2' (by norm_num)).trans (hAn.symm ▸ hAre)
    calc
      _ = |t| *((3/4:ℝ)*(1/(2*Real.log |t|)^p)) := by
        rw [coef,growth,Real.mul_rpow (by norm_num:0  ≤  (2:ℝ)) hlogpos.le]
        ring
      _   ≤   _:=mul_le_mul_of_nonneg_left h3 (abs_nonneg t)
  · unfold growth
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (hAup.trans (hAn.symm ▸ h1')) (abs_nonneg t)

lemma eventual_boundary_pos {p C:ℝ} (h:Good p C) :
    ∀ᶠ t:ℝ in atTop,coef p*growth p t  ≤  |(boundary p C t).re| ∧ |(boundary p C t).re|  ≤  growth p t := by
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_ge_atTop C,
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.log 2+Real.pi/2)] with t ht hC hlog
  simpa [abs_of_pos (show 0<t by linarith)] using boundary_compare h (t:=t)
    (by simpa [abs_of_pos (show 0<t by linarith)] using ht)
    (by simpa [abs_of_pos (show 0<t by linarith)] using hC)
    (by simpa [abs_of_pos (show 0<t by linarith)] using hlog)

lemma eventual_boundary_neg {p C:ℝ} (h:Good p C) :
    ∀ᶠ t:ℝ in atTop,coef p*growth p t  ≤  |(boundary p C (-t)).re| ∧ |(boundary p C (-t)).re|  ≤  growth p t := by
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_ge_atTop C,
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.log 2+Real.pi/2)] with t ht hC hlog
  simpa [abs_neg,abs_of_pos (show 0<t by linarith)] using boundary_compare h (t:=-t)
    (by simpa [abs_neg,abs_of_pos (show 0<t by linarith)] using ht)
    (by simpa [abs_neg,abs_of_pos (show 0<t by linarith)] using hC)
    (by simpa [abs_neg,abs_of_pos (show 0<t by linarith)] using hlog)

lemma boundary_cont {p C:ℝ} (h:Good p C) : Continuous (boundary p C) := by
  unfold boundary
  have hc : Continuous (fun t:ℝ=>(t:ℂ)*I) := by fun_prop
  have hm : MapsTo (fun t:ℝ=>(t:ℂ)*I) univ closedHalf := by intro t ht; simp [closedHalf,Complex.mul_re]
  have hg := (G_continuousOn h).comp hc.continuousOn hm
  have hg' : Continuous (fun t:ℝ=>G p C ((t:ℂ)*I)) := continuousOn_univ.mp hg
  fun_prop

lemma Phi_cont : Continuous Phi := by
  have h1:Continuous (fun u:ℝ=>Real.posLog |u|):=Real.continuous_posLog.comp continuous_abs
  have h2:Continuous (fun u:ℝ=>|u| *Real.posLog |u|):=continuous_abs.mul h1
  unfold Phi
  simpa [Real.posLog,max_comm] using h2

lemma cauchy_cont {R:ℝ} (hR:0<R) : Continuous (cauchy R) := by
  unfold cauchy
  apply continuous_const.div (by fun_prop)
  intro t
  exact (mul_pos Real.pi_pos (by positivity)).ne'

def boundaryWeighted (p C:ℝ) (t:ℝ):ℝ := cauchy 1 t*Phi (boundary p C t).re

lemma weighted_cont {p C:ℝ} (h:Good p C) : Continuous (boundaryWeighted p C) := by
  unfold boundaryWeighted
  exact (cauchy_cont (by norm_num)).mul (Phi_cont.comp (Complex.continuous_re.comp (boundary_cont h)))

lemma weighted_nonneg (p C t:ℝ) : 0  ≤  boundaryWeighted p C t :=
  mul_nonneg (cauchy_nonneg (by norm_num)) (Phi_nonneg _)

lemma cauchy_even (R t:ℝ) : cauchy R (-t)=cauchy R t := by simp [cauchy]

lemma tail_mono {f g:ℝ→ℝ} {a:ℝ} (hg:IntegrableOn g (Ioi a))
    (hf:Measurable f) (hn:∀ t∈Ioi a,0≤f t) (hfg:∀ t∈Ioi a,f t≤g t):
    IntegrableOn f (Ioi a) := by
  change Integrable f (volume.restrict (Ioi a))
  exact Integrable.mono_nonneg hg hf.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hn))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hfg))

lemma tail_compare_iff {f:ℝ→ℝ} {q a c d:ℝ} (ha:1<a) (hc:0<c) (hf:Measurable f)
    (hn:∀ t∈Ioi a,0≤f t)
    (hl:∀ t∈Ioi a,c*baseTail q t≤f t)
    (hu:∀ t∈Ioi a,f t≤d*baseTail q t):
    IntegrableOn f (Ioi a) ↔ 1<q := by
  have hm:Measurable (baseTail q):=by unfold baseTail; fun_prop
  constructor
  · intro hi
    have hI:IntegrableOn (fun t=>c*baseTail q t) (Ioi a) :=
      tail_mono hi (hm.const_mul c)
        (fun t ht=>mul_nonneg hc.le (baseTail_nonneg q t (ha.trans ht))) hl
    have hmul : IntegrableOn (fun t=>c⁻¹*(c*baseTail q t)) (Ioi a):=hI.const_mul c⁻¹
    have he:(fun t=>c⁻¹*(c*baseTail q t))=baseTail q:=by
      funext t; rw [←mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]
    rw [he] at hmul
    exact (baseTail_integrable_iff q a ha).mp hmul
  · intro hq
    have hb:IntegrableOn (baseTail q) (Ioi a):=(baseTail_integrable_iff q a ha).mpr hq
    have hd : IntegrableOn (fun t:ℝ=>d*baseTail q t) (Ioi a) volume := Integrable.const_mul hb d
    exact tail_mono hd hf hn hu

lemma whole_from_tails {f:ℝ→ℝ} {a:ℝ} (hf:Continuous f)
    (hi:IntegrableOn f (Ioi a)) (hj:IntegrableOn (fun t=>f (-t)) (Ioi a)):
    Integrable f := by
  have hneg:IntegrableOn f (Iio (-a)):=by
    have hmp : MeasurePreserving (fun t:ℝ=>-t) volume volume := Measure.measurePreserving_neg _
    have he : ((fun t:ℝ=>-t) ⁻¹' (Iio (-a)))=Ioi a:=by
      ext t; simp only [mem_preimage,mem_Iio,mem_Ioi,neg_lt_neg_iff]
    apply (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding (f:=f) (s:=Iio (-a))).mp
    rw [he]
    exact hj
  have hm:IntegrableOn f (Icc (-a) a):=hf.continuousOn.integrableOn_Icc
  have hAll:IntegrableOn f (Iio (-a)∪(Icc (-a) a∪Ioi a)):=hneg.union (hm.union hi)
  have he:Iio (-a)∪(Icc (-a) a∪Ioi a)=univ:=by
    apply eq_univ_of_forall
    intro t
    by_cases ht:t< -a
    · exact Or.inl ht
    · by_cases ha:a<t
      · exact Or.inr (Or.inr ha)
      · exact Or.inr (Or.inl ⟨le_of_not_gt ht,le_of_not_gt ha⟩)
  rw [he,integrableOn_univ] at hAll
  exact hAll

/-- Exact weighted boundary integrability, including p=2 failure. -/
theorem weighted_integrable_iff {p C:ℝ} (h:Good p C) :
    Integrable (boundaryWeighted p C) ↔ 2<p := by
  have hp:=p_pos h
  have hpos:=weighted_comparison hp (coef_pos p) (fun t=>(boundary p C t).re) (eventual_boundary_pos h)
  have hneg:=weighted_comparison hp (coef_pos p) (fun t=>(boundary p C (-t)).re) (eventual_boundary_neg h)
  change (∀ᶠ t:ℝ in atTop,(coef p/(4*Real.pi))*baseTail (p-1) t ≤ boundaryWeighted p C t ∧
    boundaryWeighted p C t ≤ (1/Real.pi)*baseTail (p-1) t) at hpos
  have hneg':∀ᶠ t:ℝ in atTop,
      (coef p/(4*Real.pi))*baseTail (p-1) t ≤ boundaryWeighted p C (-t) ∧
        boundaryWeighted p C (-t) ≤ (1/Real.pi)*baseTail (p-1) t:=by
    filter_upwards [hneg] with t ht
    simpa [boundaryWeighted,cauchy_even] using ht
  obtain ⟨T,hT⟩:=eventually_atTop.mp (hpos.and hneg')
  let a:=max T 2
  have ha:1<a:=by dsimp [a]; have hh:=le_max_right T 2; linarith
  have hh:∀ t∈Ioi a,
      ((coef p/(4*Real.pi))*baseTail (p-1) t ≤ boundaryWeighted p C t ∧
        boundaryWeighted p C t ≤ (1/Real.pi)*baseTail (p-1) t) ∧
      ((coef p/(4*Real.pi))*baseTail (p-1) t ≤ boundaryWeighted p C (-t) ∧
        boundaryWeighted p C (-t) ≤ (1/Real.pi)*baseTail (p-1) t):=by
    intro t ht; exact hT t ((le_max_left T 2).trans ht.le)
  have hc:0<coef p/(4*Real.pi):=by positivity [coef_pos p]
  have i1:IntegrableOn (boundaryWeighted p C) (Ioi a) ↔ 1<p-1:=
    tail_compare_iff ha hc (weighted_cont h).measurable (fun t _=>weighted_nonneg p C t)
      (fun t ht=>(hh t ht).1.1) (fun t ht=>(hh t ht).1.2)
  have i2:IntegrableOn (fun t=>boundaryWeighted p C (-t)) (Ioi a) ↔ 1<p-1:=
    tail_compare_iff ha hc ((weighted_cont h).comp continuous_neg).measurable (fun t _=>weighted_nonneg p C (-t))
      (fun t ht=>(hh t ht).2.1) (fun t ht=>(hh t ht).2.2)
  constructor
  · intro hi
    have := i1.mp hi.integrableOn
    linarith
  · intro hp2
    have hq:1<p-1:=by linarith
    exact whole_from_tails (weighted_cont h) (i1.mpr hq) (i2.mpr hq)

#print axioms boundary_compare
#print axioms weighted_integrable_iff
end Essen
