import GeneralRS
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Topology Interval
namespace KDC

-- For arbitrary nondecreasing u, its endpoint difference is the exact mass.
-- The cumulative integrator differs from u-u(a) only at atoms, which are
-- countable and therefore null for the ordinary Lebesgue integral.
theorem arbitrary_cumulative_ae (P : Data) (u : ℝ→ℝ) (hu : MonotoneOn u (I P))
    (hm : u P.a<u P.b) :
    cumulative (dataOfIntegrator P u hu hm) =ᵐ[lam P] fun t=>u t-u P.a := by
  let Q := dataOfIntegrator P u hu hm
  letI : NullSingletonClass (lam P) := ⟨fun _=>by unfold lam; simp⟩
  filter_upwards [atoms_ae_avoid Q (μ:=lam P),lam_carried P] with t ht htI
  have hh := integrator_discrepancy P u hu hm htI
  change Q.ν {t}=0 at ht
  change 0≤cumulative Q t-(u t-u P.a) ∧ cumulative Q t-(u t-u P.a)≤Q.ν.real {t} at hh
  have h0 : Q.ν.real {t}=0 := by simp [Measure.real,ht]
  rw [h0] at hh
  linarith

theorem arbitrary_D_source (P : Data) (u f : ℝ→ℝ) (hu : MonotoneOn u (I P))
    (hm : u P.a<u P.b) :
    D (dataOfIntegrator P u hu hm) f =
      (∫ t,f t ∂uMeasure P u hu) -
        (u P.b-u P.a)/(P.b-P.a)*(∫ t in P.a..P.b,f t) := by
  unfold D
  rw [dataOfIntegrator_mass]
  change _ - (u P.b-u P.a)/ell P*(∫ t,f t ∂lam P)=_
  unfold ell lam I
  rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le P.hab.le]
  rfl

theorem integrator_continuous_product (P : Data) (u : ℝ→ℝ) (hu : MonotoneOn u (I P))
    {g : ℝ→ℝ} (hg : Continuous g) : Integrable (fun t=>u t*g t) (lam P) := by
  let w := uClip P u
  have hmeas : Measurable w := (uClip_mono P u hu).measurable
  obtain ⟨y,hy,hmax⟩ := (I_compact P).exists_isMaxOn (I_nonempty P) hg.norm.continuousOn
  have hi : Integrable (fun t=>w t*g t) (lam P) := by
    refine Integrable.of_bound (hmeas.mul hg.measurable).aestronglyMeasurable
      ((|u P.a|+|u P.b|)*‖g y‖) ?_
    filter_upwards [lam_carried P] with t ht
    have hu1 := hu (I_a P) ht ht.1
    have hu2 := hu ht (I_b P) ht.2
    have hh : |u t|≤|u P.a|+|u P.b| := abs_le.mpr ⟨by linarith [neg_abs_le (u P.a),abs_nonneg (u P.b)],
      by linarith [le_abs_self (u P.b),abs_nonneg (u P.a)]⟩
    rw [norm_mul,show w t=u t from uClip_eq P u ht,Real.norm_eq_abs (u t)]
    exact mul_le_mul hh (hmax ht) (norm_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  apply hi.congr
  exact (lam_carried P).mono fun t ht=>by change w t*g t=u t*g t; rw [show w t=u t from uClip_eq P u ht]

theorem arbitrary_parts_continuous (P : Data) (u : ℝ→ℝ) (hu : MonotoneOn u (I P))
    (hm : u P.a<u P.b) {g g' : ℝ→ℝ} (hg : ∀ t∈I P,HasDerivAt g (g' t) t)
    (hg' : Continuous g') :
    (∫ t,g t ∂uMeasure P u hu) =
      u P.b*g P.b-u P.a*g P.a-(∫ t in P.a..P.b,u t*g' t) := by
  let Q := dataOfIntegrator P u hu hm
  have hh := stieltjes_parts Q hg hg'
  rw [dataOfIntegrator_mass] at hh
  change (∫ t,g t ∂uMeasure P u hu) =
      (u P.b-u P.a)*g P.b-(∫ t,cumulative Q t*g' t ∂lam P) at hh
  have he : (∫ t,cumulative Q t*g' t ∂lam P)=
      (∫ t,u t*g' t ∂lam P)-u P.a*(∫ t,g' t ∂lam P) := by
    have he' : (∫ t,cumulative Q t*g' t ∂lam P)=∫ t,(u t-u P.a)*g' t ∂lam P :=
      integral_congr_ae ((arbitrary_cumulative_ae P u hu hm).mono fun t ht=>by
        change cumulative Q t*g' t=(u t-u P.a)*g' t
        exact congrArg (fun x=>x*g' t) ht)
    rw [he',← integral_const_mul,← integral_sub (integrator_continuous_product P u hu hg')
      ((carried_continuous_integrable P.hab.le (lam_carried P) hg'.continuousOn).const_mul _)]
    apply integral_congr_ae
    exact ae_of_all _ fun t=>by ring
  rw [he] at hh
  have hFTC : (∫ t,g' t ∂lam P)=g P.b-g P.a := by
    unfold lam I
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le P.hab.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht=>hg t (by rwa [uIcc_of_le P.hab.le] at ht)) (hg'.intervalIntegrable _ _)
  rw [hFTC] at hh
  unfold lam I at hh
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le P.hab.le] at hh
  rw [hh]
  ring

theorem arbitrary_lower_formula (P : Data) (u : ℝ→ℝ) (hu : MonotoneOn u (I P))
    (hm : u P.a<u P.b) :
    lower (dataOfIntegrator P u hu hm) =
      -P.s*ell P*(u P.b-u P.a)/2+
        P.s/ell P*(∫ t in P.a..P.b,u t*(2*t-(P.a+P.b))) := by
  have hd (t : ℝ) : HasDerivAt (hfun P) ((2*t-(P.a+P.b))/ell P) t := by
    unfold hfun
    have hh := ((((hasDerivAt_id t).sub_const P.a).pow 2).add
      (((hasDerivAt_id t).const_sub P.b).pow 2)).div_const (2*ell P)
    have he : (2*(id t-P.a)^(2-1)*1 + 2*(P.b-id t)^(2-1)*(-1))/(2*ell P) =
        (2*t-(P.a+P.b))/ell P := by
      simp only [id_eq,Nat.reduceSub,pow_one,mul_one]
      field_simp [ne_of_gt (ell_pos P)]
      ring
    change HasDerivAt (fun t=>((t-P.a)^2+(P.b-t)^2)/(2*ell P)) _ t at hh
    simpa only [Nat.cast_ofNat,he] using! hh
  have hh := arbitrary_parts_continuous P u hu hm (fun t _=>hd t) (by fun_prop)
  have he1 : hfun P P.a=ell P/2 := by
    unfold hfun ell
    field_simp [ne_of_gt (sub_pos.mpr P.hab)]
    ring
  have he2 : hfun P P.b=ell P/2 := by
    unfold hfun ell
    field_simp [ne_of_gt (sub_pos.mpr P.hab)]
    ring
  change -P.s*(∫ t,hfun P t ∂uMeasure P u hu)=_
  rw [hh,he1,he2]
  have he' : (∫ t in P.a..P.b,u t*((2*t-(P.a+P.b))/ell P)) =
      (∫ t in P.a..P.b,u t*(2*t-(P.a+P.b)))/ell P := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [he']
  ring

theorem arbitrary_upper46_formula (P : Data) (u : ℝ→ℝ) (hu : MonotoneOn u (I P))
    (hm : u P.a<u P.b) {f : ℝ→ℝ} (hf : Admissible P f) (hsm : ContDiff ℝ ⊤ f) :
    U (dataOfIntegrator P u hu hm) f =
      ell P/2*P.s*(u P.b-u P.a) -
      (∫ t in P.a..P.b,u t*(deriv f t+(t-mid P)*deriv (deriv f) t)) := by
  have hd : Differentiable ℝ f := hsm.differentiable (by simp)
  have hd' : ContDiff ℝ ⊤ (deriv f) := hsm.deriv'
  have hdd : Differentiable ℝ (deriv f) := hd'.differentiable (by simp)
  have hg (t : ℝ) : HasDerivAt (fun t=>(t-mid P)*deriv f t)
      (deriv f t+(t-mid P)*deriv (deriv f) t) t := by
    simpa [id] using! (((hasDerivAt_id t).sub_const (mid P)).mul (hdd t).hasDerivAt)
  have hg' : Continuous (fun t=>deriv f t+(t-mid P)*deriv (deriv f) t) :=
    hd'.continuous.add ((continuous_id.sub continuous_const).mul (hd'.continuous_deriv (by simp)))
  have hh := arbitrary_parts_continuous P u hu hm (fun t _=>hg t) hg'
  let Q := dataOfIntegrator P u hu hm
  have hU : U Q f=∫ t,(t-mid P)*deriv f t ∂uMeasure P u hu := by
    unfold U
    apply carried_integral_congr (uMeasure_carried P u hu)
    intro t ht
    change (t-mid P)*derivWithin f (I P) t=(t-mid P)*deriv f t
    rw [(hd t).hasDerivAt.hasDerivWithinAt.derivWithin (I_unique P t ht)]
  have he1 : deriv f P.a= -P.s := by
    rw [← (hd P.a).hasDerivAt.hasDerivWithinAt.derivWithin (I_unique P _ (I_a P)),hf.2.2.1]
  have he2 : deriv f P.b=P.s := by
    rw [← (hd P.b).hasDerivAt.hasDerivWithinAt.derivWithin (I_unique P _ (I_b P)),hf.2.2.2]
  change U Q f=_
  rw [hU,hh,he1,he2]
  unfold mid ell
  ring

theorem arbitrary_original_RS (P : Data) (u : ℝ→ℝ) (hu : MonotoneOn u (I P))
    (hm : u P.a<u P.b) {f : ℝ→ℝ} (hf : Admissible P f) :
    HasRSIntegralFor (dataOfIntegrator P u hu hm) u f
      (∫ t,f t ∂uMeasure P u hu) ∧
    HasRSIntegralFor (dataOfIntegrator P u hu hm) u
      (fun t=>(t-mid P)*derivWithin f (I P) t) (U (dataOfIntegrator P u hu hm) f) := by
  exact ⟨arbitrary_RiemannStieltjes P u hu hm hf.2.1.continuousOn,
    arbitrary_RiemannStieltjes P u hu hm
      ((continuous_id.sub continuous_const).continuousOn.mul (derivWithin_continuousOn P f hf))⟩

#print axioms arbitrary_original_RS
#print axioms arbitrary_lower_formula
#print axioms arbitrary_upper46_formula
end KDC
