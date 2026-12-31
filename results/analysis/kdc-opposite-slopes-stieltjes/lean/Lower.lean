import Envelopes
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Topology Interval
namespace KDC

noncomputable def bary (P : Data) : ℝ := (∫ t,t ∂P.ν)/M P
noncomputable def varianceMass (P : Data) : ℝ := ∫ t,(t-bary P)^2 ∂P.ν

theorem bary_mem (P : Data) : bary P∈I P := by
  have hi : Integrable (fun t:ℝ=>t) P.ν :=
    carried_continuous_integrable P.hab.le (I_carried P) continuous_id.continuousOn
  have h1 := carried_const_le_integral (I_carried P) hi (fun t ht=>ht.1)
  have h2 := carried_integral_le_const (I_carried P) hi (fun t ht=>ht.2)
  change P.a≤bary P ∧ bary P≤P.b
  unfold bary M
  exact ⟨(le_div_iff₀ P.mass_pos).mpr (by simpa [mul_comm] using h1),
    (div_le_iff₀ P.mass_pos).mpr (by simpa [mul_comm] using h2)⟩

theorem variance_nonneg (P : Data) : 0≤varianceMass P :=
    integral_nonneg fun t=>sq_nonneg _

theorem squared_decomposition (P : Data) (z : ℝ) :
    (∫ t,(t-z)^2 ∂P.ν)=varianceMass P+M P*(bary P-z)^2 := by
  have h1 : Integrable (fun t=>(t-bary P)^2) P.ν :=
    carried_continuous_integrable P.hab.le (I_carried P) (by fun_prop)
  have h2 : Integrable (fun t=> t-bary P) P.ν :=
    carried_continuous_integrable P.hab.le (I_carried P) (by fun_prop)
  have hi : Integrable (fun t:ℝ=>t) P.ν :=
    carried_continuous_integrable P.hab.le (I_carried P) continuous_id.continuousOn
  have hz : (∫ t,t-bary P ∂P.ν)=0 := by
    rw [integral_sub hi (integrable_const _),integral_const_mass]
    unfold bary M
    field_simp [ne_of_gt P.mass_pos]
    <;> ring
  have he : (fun t:ℝ=>(t-z)^2) = fun t=>(t-bary P)^2+2*(bary P-z)*(t-bary P)+(bary P-z)^2 := by
    funext t; ring
  rw [he]
  have h : (∫ t,(t-bary P)^2+2*(bary P-z)*(t-bary P)+(bary P-z)^2 ∂P.ν) =
    (∫ t,(t-bary P)^2 ∂P.ν)+2*(bary P-z)*(∫ t,t-bary P ∂P.ν)+M P*(bary P-z)^2 := by
    unfold M
    rw [← integral_const_mass (μ:=P.ν),← integral_const_mul,← integral_add h1 (h2.const_mul _)]
    simpa only [Pi.add_apply] using integral_add (h1.add (h2.const_mul (2*(bary P-z)))) (integrable_const ((bary P-z)^2))
  rw [h,hz,mul_zero,add_zero]
  rfl

theorem lower_kernel_inequality (P : Data) {t z : ℝ} (ht : t∈I P) (hz : z∈I P) :
    (t-z)^2/ell P ≤ |t-z|+hfun P t-hfun P z := by
  change t∈Icc P.a P.b at ht
  change z∈Icc P.a P.b at hz
  unfold hfun
  rcases le_total z t with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hh : 0≤(t-z)*(z-P.a) := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hz.1)
    have hpos := ell_pos P
    unfold ell at *
    field_simp [hpos.ne',hpos]
    nlinarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have hh : 0≤(z-t)*(P.b-z) := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hz.2)
    have hpos := ell_pos P
    unfold ell at *
    field_simp [hpos.ne',hpos]
    nlinarith

theorem H_lower_gap (P : Data) {z : ℝ} (hz : z∈I P) :
    P.s/ell P*varianceMass P ≤ H P z-lower P := by
  have h1 : Integrable (fun t=>|t-z|) P.ν :=
    carried_continuous_integrable P.hab.le (I_carried P) (by fun_prop)
  have h2 : Integrable (hfun P) P.ν :=
    carried_continuous_integrable P.hab.le (I_carried P) (by unfold hfun; fun_prop)
  have h3 : Integrable (fun t=>(t-z)^2) P.ν :=
    carried_continuous_integrable P.hab.le (I_carried P) (by fun_prop)
  have hh : (∫ t,(t-z)^2/ell P ∂P.ν)≤(∫ t,|t-z|+hfun P t-hfun P z ∂P.ν) := by
    apply integral_mono_ae (h3.div_const _) ((h1.add h2).sub (integrable_const _))
    exact (I_carried P).mono fun t ht=>lower_kernel_inequality P ht hz
  have he : (∫ t,|t-z|+hfun P t-hfun P z ∂P.ν)=
      (∫ t,|t-z| ∂P.ν)+(∫ t,hfun P t ∂P.ν)-M P*hfun P z := by
    unfold M
    rw [← integral_const_mass (μ:=P.ν),← integral_add h1 h2]
    simpa using integral_sub (h1.add h2) (integrable_const (hfun P z))
  rw [integral_div,squared_decomposition,he] at hh
  have hp := mul_nonneg (M_pos P).le (sq_nonneg (bary P-z))
  have hh' : varianceMass P/ell P≤(∫ t,|t-z| ∂P.ν)+(∫ t,hfun P t ∂P.ν)-M P*hfun P z :=
    (div_le_div_of_nonneg_right (by linarith : varianceMass P≤varianceMass P+M P*(bary P-z)^2) (ell_pos P).le).trans hh
  have hmul := mul_le_mul_of_nonneg_left hh' P.hs.le
  unfold H lower
  linarith [show P.s/ell P*varianceMass P=P.s*(varianceMass P/ell P) by ring]

theorem lower_variance_correction (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) :
    D P f-lower P ≥ P.s/ell P*varianceMass P := by
  obtain ⟨z,hz,he⟩ := D_in_H_range P f hf
  rw [←he]
  exact H_lower_gap P hz

def PointMass (P : Data) : Prop := ∃ z∈I P, ∀ᵐ t∂P.ν,t=z

theorem pointMass_iff_variance_zero (P : Data) : PointMass P ↔ varianceMass P=0 := by
  constructor
  · rintro ⟨z,hz,he⟩
    have hz0 : (∫ t,(t-z)^2 ∂P.ν)=0 := by
      have hh := integral_congr_ae (he.mono fun t ht=>show (t-z)^2=(0:ℝ) by simp [ht])
      simpa using hh
    rw [squared_decomposition] at hz0
    have := variance_nonneg P
    have := mul_nonneg (M_pos P).le (sq_nonneg (bary P-z))
    linarith
  · intro h
    refine ⟨bary P,bary_mem P,?_⟩
    have hi : Integrable (fun t=>(t-bary P)^2) P.ν :=
      carried_continuous_integrable P.hab.le (I_carried P) (by fun_prop)
    have he := (integral_eq_zero_iff_of_nonneg (fun _=>sq_nonneg _) hi).mp h
    filter_upwards [he] with t ht
    simpa using sub_eq_zero.mp (sq_eq_zero_iff.mp ht)

theorem pointMass_iff_dirac (P : Data) :
    PointMass P ↔ ∃ z∈I P,P.ν=(P.ν univ) • Measure.dirac z := by
  constructor
  · rintro ⟨z,hz,h⟩
    refine ⟨z,hz,?_⟩
    apply Measure.ext
    intro S hS
    rw [Measure.smul_apply,Measure.dirac_apply' _ hS]
    by_cases hzS : z∈S
    · have he : P.ν S=P.ν univ := measure_congr (h.mono fun t ht=>by apply propext; change t∈S ↔ t∈univ; simp [ht,hzS])
      simp [hzS,he]
    · have he : P.ν S=P.ν ∅ := measure_congr (h.mono fun t ht=>by apply propext; change t∈S ↔ t∈(∅:Set ℝ); simp [ht,hzS])
      simp [hzS,he]
  · rintro ⟨z,hz,he⟩
    refine ⟨z,hz,?_⟩
    rw [ae_iff]
    change P.ν {z}ᶜ=0
    rw [he,Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton z).compl]
    simp

theorem H_at_pointMass (P : Data) {z : ℝ} (hz : ∀ᵐ t∂P.ν,t=z) :
    H P z=lower P := by
  have h1 : (∫ t,|t-z| ∂P.ν)=0 := by
    have hh := integral_congr_ae (hz.mono fun t ht=>show |t-z|=(0:ℝ) by simp [ht])
    simpa using hh
  have h2 : (∫ t,hfun P t ∂P.ν)=M P*hfun P z := by
    unfold M
    rw [← integral_const_mass (μ:=P.ν)]
    exact integral_congr_ae (hz.mono fun t ht=>by rw [ht])
  unfold H lower
  rw [h1,h2]
  ring

theorem fixed_lower_sharp_iff (P : Data) (smooth : Bool) :
    lower P ∈ closure (dRange P smooth) ↔ PointMass P := by
  rw [dRange_closure]
  constructor
  · rintro ⟨z,hz,he⟩
    have h := H_lower_gap P hz
    rw [he,sub_self] at h
    have hp : 0<P.s/ell P := div_pos P.hs (ell_pos P)
    have hh : varianceMass P=0 := le_antisymm (nonpos_of_mul_nonpos_right h hp) (variance_nonneg P)
    exact (pointMass_iff_variance_zero P).mpr hh
  · rintro ⟨z,hz,h⟩
    exact ⟨z,hz,H_at_pointMass P h⟩

#print axioms lower_variance_correction
#print axioms fixed_lower_sharp_iff
end KDC
