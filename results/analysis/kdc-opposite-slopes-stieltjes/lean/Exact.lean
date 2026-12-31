import Source
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Topology Interval
namespace KDC

noncomputable def numeratorG (P : Data) (z : ℝ) :=
  (z-P.a)^2*P.ν.real (Ioc z P.b)+(P.b-z)^2*P.ν.real (Ico P.a z)

theorem numeratorG_eq (P : Data) {z : ℝ} (hz : z∈Z P) :
    numeratorG P z=ell P*G P z := by
  rw [G_source_exact P hz]
  unfold numeratorG
  field_simp [ne_of_gt (ell_pos P)]

theorem upper_surplus_infimum_literal (P : Data) (smooth : Bool) :
    sInf (sRange P smooth)=P.s/ell P*sInf (numeratorG P '' Z P) := by
  have hb : BddBelow (numeratorG P '' Z P) := by
    refine ⟨0,?_⟩
    rintro r ⟨z,hz,rfl⟩
    rw [numeratorG_eq P hz]
    exact mul_nonneg (ell_pos P).le (G_nonneg P z)
  have hlo : ell P*sInf (G P '' Z P)≤sInf (numeratorG P '' Z P) := by
    apply le_csInf ((Z_nonempty P).image _)
    rintro r ⟨z,hz,rfl⟩
    rw [numeratorG_eq P hz]
    exact mul_le_mul_of_nonneg_left (csInf_le (G_range_bddBelow P) (mem_image_of_mem _ hz)) (ell_pos P).le
  have hhi : sInf (numeratorG P '' Z P)≤ell P*sInf (G P '' Z P) := by
    have hh : sInf (numeratorG P '' Z P)/ell P≤sInf (G P '' Z P) := by
      apply le_csInf ((Z_nonempty P).image _)
      rintro r ⟨z,hz,rfl⟩
      apply (div_le_iff₀ (ell_pos P)).mpr
      rw [mul_comm,← numeratorG_eq P hz]
      exact csInf_le hb (mem_image_of_mem _ hz)
    exact (by simpa [mul_comm] using (div_le_iff₀ (ell_pos P)).mp hh)
  rw [upper_surplus_infimum,le_antisymm hhi hlo]
  field_simp [ne_of_gt (ell_pos P)]

noncomputable def probability (P : Data) : Measure ℝ := (P.ν univ)⁻¹ • P.ν

theorem measure_mass_ne_zero (P : Data) : P.ν univ ≠0 := by
  intro h; have hp := P.mass_pos; simp [Measure.real,h] at hp

instance (P : Data) : IsProbabilityMeasure (probability P) := by
  constructor
  unfold probability
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel (measure_mass_ne_zero P) (measure_ne_top P.ν univ)]

theorem probability_mean (P : Data) : (∫ t,t ∂probability P)=bary P := by
  unfold probability bary M
  rw [integral_smul_measure,ENNReal.toReal_inv]
  simp [smul_eq_mul,Measure.real,div_eq_mul_inv,mul_comm]

theorem variance_probability_normalization (P : Data) :
    varianceMass P=M P*(∫ t,(t-(∫ x,x ∂probability P))^2 ∂probability P) := by
  rw [probability_mean]
  unfold probability varianceMass M
  rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  change _=P.ν.real univ*((P.ν.real univ)⁻¹*(∫ t,(t-bary P)^2 ∂P.ν))
  field_simp [ne_of_gt P.mass_pos]

-- Degenerate opposite slopes both zero force f to be constant on the interval.
theorem zero_slopes_constant (P : Data) {f : ℝ→ℝ} (hc : ConvexOn ℝ (I P) f)
    (hd : DifferentiableOn ℝ f (I P)) (ha : derivWithin f (I P) P.a=0)
    (hb : derivWithin f (I P) P.b=0) :
    ∀ x∈I P,f x=f P.a := by
  have hm := hc.monotoneOn_derivWithin hd
  have hzero (x : ℝ) (hx : x∈I P) : derivWithin f (I P) x=0 := by
    have hlo := hm (I_a P) hx hx.1
    have hhi := hm hx (I_b P) hx.2
    rw [ha] at hlo
    rw [hb] at hhi
    exact le_antisymm hhi hlo
  apply eq_of_derivWithin_eq hd (differentiableOn_const (c:=f P.a))
  · intro x hx
    change derivWithin f (I P) x = derivWithin (fun _ : ℝ=>f P.a) (I P) x
    rw [hzero x (mem_Icc_of_Ico hx)]
    exact ((hasDerivAt_const x (f P.a)).hasDerivWithinAt.derivWithin (I_unique P x (mem_Icc_of_Ico hx))).symm
  · rfl

-- The explicit sequences used for both sharpness limits are globally smooth.
def globalDRange (P : Data) : Set ℝ :=
  {d | ∃ f : ℝ→ℝ, Admissible P f ∧ ContDiff ℝ ⊤ f ∧ D P f=d}

def globalPairRange (P : Data) : Set (ℝ×ℝ) :=
  {(d,u) | ∃ f : ℝ→ℝ, Admissible P f ∧ ContDiff ℝ ⊤ f ∧ D P f=d ∧ U P f=u}

theorem globalD_closure (P : Data) : closure (globalDRange P)=H P '' I P := by
  apply le_antisymm
  · exact closure_minimal (fun d ⟨f,hf,_,hd⟩=>hd ▸ D_in_H_range P f hf) (H_range_closed P)
  · have hs : Ioo P.a P.b ⊆ H P ⁻¹' closure (globalDRange P) := by
      intro z hz
      apply mem_closure_of_tendsto (approx_D_limit P hz)
      exact Eventually.of_forall fun n=>⟨approx P z (eps n),(approx_admissible P z (eps_pos n)).1,
        approx_globalSmooth P z (eps_pos n),rfl⟩
    have hh := closure_minimal hs (isClosed_closure.preimage (H_continuous P))
    rw [closure_Ioo (ne_of_lt P.hab)] at hh
    rintro d ⟨z,hz,rfl⟩
    exact hh hz

theorem global_H_G_pair_mem (P : Data) {z : ℝ} (hz : z∈Z P) :
    (H P z,H P z+P.s*G P z)∈closure (globalPairRange P) := by
  have hD := approx_D_limit P hz.1
  have hS := approx_surplus_limit P hz.1 hz.2
  have hU : Tendsto (fun n=>U P (approx P z (eps n))) atTop (𝓝 (H P z+P.s*G P z)) := by
    simpa using hD.add hS
  apply mem_closure_of_tendsto (hD.prodMk_nhds hU)
  exact Eventually.of_forall fun n=>⟨approx P z (eps n),(approx_admissible P z (eps_pos n)).1,
    approx_globalSmooth P z (eps_pos n),rfl,rfl⟩

theorem global_historical_sharpness :
    lower base∈closure (globalDRange base) ∧ ((1/4:ℝ),(1/4:ℝ))∈closure (globalPairRange base) := by
  constructor
  · rw [globalD_closure,← dRange_closure base true]
    exact (fixed_lower_sharp_iff base true).mpr base_pointMass
  · obtain ⟨z,hZ,hz⟩ := seq_Z_left base
    have hD := (H_continuous base).continuousAt.tendsto.comp hz
    have hG := G_left_limit_zero base hZ hz base_alpha_zero
    have hh : Tendsto (fun n=>(H base (z n),H base (z n)+base.s*G base (z n))) atTop
        (𝓝 (H base base.a,H base base.a)) := by
      simpa [Function.comp_def] using hD.prodMk_nhds (hD.add ((tendsto_const_nhds (x:=base.s)).mul hG))
    rw [← base_H_a]
    exact isClosed_closure.mem_of_tendsto hh (Eventually.of_forall fun n=>global_H_G_pair_mem base (hZ n))

noncomputable def lower45 (P : Data) :=
  -P.s*ell P*(cumulative P P.b-cumulative P P.a)/2+
    P.s/ell P*(∫ t in P.a..P.b,cumulative P t*(2*t-(P.a+P.b)))
noncomputable def upper46 (P : Data) (f : ℝ→ℝ) :=
  ell P/2*P.s*(cumulative P P.b-cumulative P P.a)
    -(∫ t in P.a..P.b,cumulative P t*(deriv f t+(t-mid P)*deriv (deriv f) t))

theorem historical_cor1_cor2_lower (c : ℝ) (hc : c<1) :
    ∃ f : ℝ→ℝ,Admissible base f ∧ ContDiff ℝ ⊤ f ∧ D base f<c*lower45 base := by
  unfold lower45
  rw [← lower_source_formula]
  by_contra! h
  have hs : globalDRange base ⊆ Ici (c*lower base) := by
    rintro d ⟨f,hf,hsm,rfl⟩
    exact h f hf hsm
  have hbad := closure_minimal hs isClosed_Ici global_historical_sharpness.1
  change c*lower base≤lower base at hbad
  rw [base_lower] at hbad
  nlinarith

theorem historical_cor1_cor2_upper (c : ℝ) (hc : c<1) :
    ∃ f : ℝ→ℝ,Admissible base f ∧ ContDiff ℝ ⊤ f ∧
      c*U base f<D base f ∧ c*upper46 base f<D base f := by
  have hex : ∃ f : ℝ→ℝ,Admissible base f ∧ ContDiff ℝ ⊤ f ∧ c*U base f<D base f := by
    by_contra! h
    let S : Set (ℝ×ℝ) := {x | x.1≤c*x.2}
    have hs : globalPairRange base ⊆ S := by
      rintro ⟨d,u⟩ ⟨f,hf,hsm,hD,hU⟩
      change d≤c*u
      rw [←hD,←hU]
      exact h f hf hsm
    have hclosed : IsClosed S := isClosed_le continuous_fst (continuous_const.mul continuous_snd)
    have hbad := closure_minimal hs hclosed global_historical_sharpness.2
    change (1/4:ℝ)≤c*(1/4:ℝ) at hbad
    nlinarith
  obtain ⟨f,hf,hsm,hh⟩ := hex
  refine ⟨f,hf,hsm,hh,?_⟩
  unfold upper46
  rw [← upper_source_formula_smooth base hf hsm]
  exact hh

#print axioms upper_surplus_infimum_literal
#print axioms variance_probability_normalization
#print axioms historical_cor1_cor2_lower
#print axioms historical_cor1_cor2_upper
end KDC
