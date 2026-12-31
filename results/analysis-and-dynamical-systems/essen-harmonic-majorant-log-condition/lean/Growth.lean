import Theory
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Complex Real Set Filter MeasureTheory
open scoped Topology
namespace Essen

lemma real_G_bounds {p C R:ℝ} (h:Good p C) (hR:2 ≤ R) (hC:C ≤ R):
    growth p R/(2:ℝ)^p ≤ ‖G p C (R:ℂ)‖ ∧
    ‖G p C (R:ℂ)‖ ≤ growth p R := by
  have hR0:0<R:=by linarith
  have hl:0<Real.log R:=Real.log_pos (by linarith)
  have h1:Real.log R ≤ Real.log (C+R):=Real.log_le_log hR0 (by linarith [C_pos h])
  have h2:Real.log (C+R) ≤ 2*Real.log R:=by
    calc
      _ ≤ Real.log (2*R):=Real.log_le_log (by linarith [C_pos h]) (by linarith)
      _ ≤ _:=by rw [Real.log_mul (by norm_num: (2:ℝ)≠0) hR0.ne']; linarith [Real.log_le_log (by norm_num:0<(2:ℝ)) hR]
  have hp:= (p_pos h).le
  rw [GReal h hR0.le,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hR0 (Real.rpow_pos_of_pos (hl.trans_le h1) p))]
  constructor
  · rw [growth,div_div,←Real.mul_rpow hl.le (by norm_num:0≤(2:ℝ))]
    apply div_le_div_of_nonneg_left hR0.le
    · exact Real.rpow_pos_of_pos (hl.trans_le h1) p
    · exact Real.rpow_le_rpow (hl.trans_le h1).le (by simpa [mul_comm] using h2) hp
  · unfold growth
    exact div_le_div_of_nonneg_left hR0.le (Real.rpow_pos_of_pos hl p) (Real.rpow_le_rpow hl.le h1 hp)

lemma XR_bounds {p C:ℝ} (h:Good p C) :
    ∀ᶠ R:ℝ in atTop,growth p R/(2:ℝ)^p-‖G p C 1‖ ≤ ‖XR p C R‖ ∧
    ‖XR p C R‖ ≤ 2*growth p R := by
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop C,
    (growth_tendsto p (p_pos h)).eventually_ge_atTop ‖G p C 1‖] with R hR hC hg
  have hb:=real_G_bounds h hR hC
  have he:‖XR p C R‖=‖G p C (R:ℂ)-G p C 1‖:=by simp [XR]
  rw [he]
  constructor
  · have ht:=norm_add_le (G p C (R:ℂ)-G p C 1) (G p C 1)
    rw [sub_add_cancel] at ht
    linarith [hb.1]
  · linarith [norm_sub_le (G p C (R:ℂ)) (G p C 1),hb.2]

lemma XR_norm_tendsto {p C:ℝ} (h:Good p C) : Tendsto (fun R:ℝ=>‖XR p C R‖) atTop atTop := by
  refine tendsto_atTop.mpr ?_
  intro M
  have htwo:0<(2:ℝ)^p:=Real.rpow_pos_of_pos (by norm_num) p
  filter_upwards [XR_bounds h,(growth_tendsto p (p_pos h)).eventually_ge_atTop ((M+‖G p C 1‖)*(2:ℝ)^p)] with R hb hg
  exact (show M ≤ growth p R/(2:ℝ)^p-‖G p C 1‖ by
    exact le_sub_iff_add_le.mpr ((le_div_iff₀ htwo).mpr hg)).trans hb.1

theorem D_unbounded {p C:ℝ} (h:Good p C):UnboundedNorm (D p C) := by
  intro M
  obtain ⟨R,hR,hn⟩:=((eventually_gt_atTop (0:ℝ)).and ((XR_norm_tendsto h).eventually_gt_atTop M)).exists
  exact ⟨XR p C R,XR_mem h hR,hn⟩

lemma XR_inv {p C R:ℝ} (Conf:ConformalImage (F p C)) (hR:0<R) :
    cayley (Conf.inv (XR p C R))=(R:ℂ) := by
  have hh:(R:ℂ)∈half:=by simpa [half] using hR
  have ht:XR p C R=F p C (inverseCayley (R:ℂ)):=by simp [XR,F,cayley_inverse hh]
  rw [ht,Conf.left_inv (inverse_disk hh),cayley_inverse hh]

lemma XR_poisson {p C R:ℝ} (Conf:ConformalImage (F p C)) (hR:0<R):
    ψ p C Conf (XR p C R) = ∫ t:ℝ,cauchy R t*|(boundary p C t).re| := by
  simp [ψ,poissonCoord,XR_inv Conf hR,kernel_real]

lemma XR_kernel_integrable (K:KnownHardyPoisson) {p C R:ℝ} (h:Good p C)
    (Conf:ConformalImage (F p C)) (hR:0<R) :
    Integrable (fun t:ℝ=>cauchy R t*|(boundary p C t).re|) := by
  have hh:=K.kernel_integrable _ _ Conf abs (F_H1 h) (family_trace h) continuous_abs abs_nonneg
    (K.abs_integrable _ _ (F_H1 h) (family_trace h)) (XR p C R) (XR_mem h hR)
  simpa [XR_inv Conf hR,kernel_real] using hh

def growConst (p:ℝ):ℝ:=coef p/(2*Real.pi*(p-1))
lemma growConst_pos {p:ℝ} (hp:1<p) : 0<growConst p:=by unfold growConst; positivity [coef_pos p]

/-- A quantitative lower bound for the least harmonic majorant along the
escape ray. The logarithmic factor is essential and comes from integrating
the entire positive boundary tail. -/
theorem XR_lower (K:KnownHardyPoisson) {p C:ℝ} (h:Good p C)
    (Conf:ConformalImage (F p C)) :
    ∀ᶠ R:ℝ in atTop,growConst p*growth p R*Real.log R ≤ ψ p C Conf (XR p C R) := by
  obtain ⟨T,hT⟩:=eventually_atTop.mp (eventual_boundary_pos h)
  filter_upwards [eventually_ge_atTop T,eventually_gt_atTop (1:ℝ)] with R hRT hR
  have hR0:0<R:=by linarith
  have hp:1<p:=h.1
  let c:=coef p*R/(2*Real.pi)
  have hc:0<c:=by dsimp [c]; positivity [coef_pos p]
  let v:ℝ→ℝ:=fun t=>cauchy R t*|(boundary p C t).re|
  have hv:Integrable v:=XR_kernel_integrable K h Conf hR0
  have hn:∀ t,0≤v t:=fun t=>mul_nonneg (cauchy_nonneg hR0.le) (abs_nonneg _)
  have hI:IntegrableOn (fun t:ℝ=>c*baseTail p t) (Ioi R) volume:=
    Integrable.const_mul ((baseTail_integrable_iff p R hR).mpr hp) c
  have hcmp:∀ t∈Ioi R,c*baseTail p t≤v t:=by
    intro t ht
    have htR:R<t:=ht
    have ht1:1<t:=hR.trans htR
    have ht0:0<t:=by linarith
    have hk:R/(2*Real.pi*t^2)≤cauchy R t:=by
      unfold cauchy
      apply div_le_div_of_nonneg_left hR0.le (by positivity)
      have htq:R^2≤t^2:=by nlinarith
      calc
        Real.pi*(R^2+t^2) ≤ Real.pi*(t^2+t^2):=mul_le_mul_of_nonneg_left (add_le_add_left htq _) Real.pi_pos.le
        _ = 2*Real.pi*t^2:=by ring
    have hb:coef p*growth p t≤|(boundary p C t).re|:=(hT t (hRT.trans htR.le)).1
    calc
      _ = (R/(2*Real.pi*t^2))*(coef p*growth p t):=by
        rw [baseTail_eq ht1,growth]
        dsimp [c]
        field_simp [ht0.ne',Real.pi_ne_zero,(Real.rpow_pos_of_pos (Real.log_pos ht1) p).ne'] <;> ring
      _ ≤ v t:=mul_le_mul hk hb (mul_nonneg (coef_pos p).le (growth_pos p t ht1).le) (cauchy_nonneg hR0.le)
  have hmono: (∫ t in Ioi R,c*baseTail p t)≤∫ t in Ioi R,v t :=
    integral_mono_ae hI hv.integrableOn (ae_restrict_iff' measurableSet_Ioi |>.mpr (ae_of_all _ hcmp))
  have hwhole:(∫ t in Ioi R,v t)≤∫ t:ℝ,v t :=
    setIntegral_le_integral hv (ae_of_all _ hn)
  have he:(∫ t in Ioi R,c*baseTail p t)=growConst p*growth p R*Real.log R:=by
    rw [integral_const_mul,baseTail_integral hp hR]
    unfold growConst growth c
    rw [Real.rpow_sub (Real.log_pos hR),Real.rpow_one]
    field_simp [Real.pi_ne_zero,sub_ne_zero.mpr (ne_of_gt hp),(Real.rpow_pos_of_pos (Real.log_pos hR) p).ne'] <;> ring
  rw [XR_poisson Conf hR0,←he]
  exact hmono.trans hwhole

theorem XR_ratio_tendsto (K:KnownHardyPoisson) {p C:ℝ} (h:Good p C)
    (Conf:ConformalImage (F p C)) :
    Tendsto (fun R:ℝ=>ψ p C Conf (XR p C R)/‖XR p C R‖) atTop atTop := by
  refine tendsto_atTop.mpr ?_
  intro M
  have hc:=growConst_pos h.1
  filter_upwards [eventually_gt_atTop (1:ℝ),XR_bounds h,XR_lower K h Conf,
    (XR_norm_tendsto h).eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (2*max M 0/growConst p)] with R hR hb hl hn hg
  have hM:0≤max M 0:=le_max_right _ _
  have h1:2*max M 0≤growConst p*Real.log R:=by
    simpa [mul_comm] using (div_le_iff₀ hc).mp hg
  have h2: max M 0*‖XR p C R‖≤max M 0*(2*growth p R):=mul_le_mul_of_nonneg_left hb.2 hM
  have h3:=mul_le_mul_of_nonneg_right h1 (growth_pos p R hR).le
  have h4:max M 0*‖XR p C R‖≤ψ p C Conf (XR p C R):=
    h2.trans (by calc
      _ = (2*max M 0)*growth p R:=by ring
      _ ≤ (growConst p*Real.log R)*growth p R:=h3
      _ = growConst p*growth p R*Real.log R:=by ring
      _ ≤ _:=hl)
  exact (le_max_left M 0).trans ((le_div_iff₀ hn).mpr h4)

theorem XR_not_linear (K:KnownHardyPoisson) {p C:ℝ} (h:Good p C)
    (Conf:ConformalImage (F p C)) : ¬LinearGrowth (D p C) (ψ p C Conf) := by
  rintro ⟨M,S,hM,hS,hh⟩
  have hev:∀ᶠ R:ℝ in atTop,0<R ∧ S≤‖XR p C R‖ ∧
      0<‖XR p C R‖ ∧ M < ψ p C Conf (XR p C R)/‖XR p C R‖:=by
    filter_upwards [eventually_gt_atTop (0:ℝ),(XR_norm_tendsto h).eventually_ge_atTop S,
       (XR_norm_tendsto h).eventually_gt_atTop (0:ℝ), (XR_ratio_tendsto K h Conf).eventually_gt_atTop M] with R hR hs hn hm
    exact ⟨hR,hs,hn,hm⟩
  obtain ⟨R,hR,hs,hn,hm⟩:=hev.exists
  exact hm.not_ge ((div_le_iff₀ hn).mpr (hh _ (XR_mem h hR) hs))

#print axioms XR_ratio_tendsto
#print axioms XR_lower
#print axioms XR_not_linear
#print axioms D_unbounded
end Essen
