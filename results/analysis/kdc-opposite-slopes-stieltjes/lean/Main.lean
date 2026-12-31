import LiteralSmooth
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Topology Interval
namespace KDC

-- The two original fixed-measure conclusions in exactly the published form,
-- for every differentiable convex integrand with truly opposite slopes.
theorem fixed_integrator_envelopes (P : Data) :
    closure (dRange P false)=H P '' I P ∧
    sInf (sRange P false)=P.s/ell P*sInf (numeratorG P '' Z P) :=
  ⟨dRange_closure P false,upper_surplus_infimum_literal P false⟩

theorem fixed_integrator_envelopes_CInfinity (P : Data) :
    closure (cinfDRange P)=H P '' I P ∧
    sInf (cinfSRange P)=P.s/ell P*sInf (numeratorG P '' Z P) :=
  ⟨cinf_D_closure P,cinf_upper_infimum P⟩

theorem lower_sharp_dirac (P : Data) (smooth : Bool) :
    lower P ∈ closure (dRange P smooth) ↔ ∃ z∈I P,P.ν=(P.ν univ) • Measure.dirac z :=
  (fixed_lower_sharp_iff P smooth).trans (pointMass_iff_dirac P)

theorem upper_sharp_atoms (P : Data) (smooth : Bool) :
    sInf (sRange P smooth)=0 ↔ P.ν {P.a}=0 ∨ P.ν {P.b}=0 := by
  rw [fixed_upper_sharp_iff]
  unfold alpha beta
  rw [measureReal_eq_zero_iff,measureReal_eq_zero_iff]

theorem lower_sharp_dirac_CInfinity (P : Data) :
    lower P∈closure (cinfDRange P) ↔ ∃ z∈I P,P.ν=(P.ν univ) • Measure.dirac z :=
  (cinf_fixed_lower_sharp P).trans (pointMass_iff_dirac P)

theorem upper_sharp_atoms_CInfinity (P : Data) :
    sInf (cinfSRange P)=0 ↔ P.ν {P.a}=0 ∨ P.ν {P.b}=0 := by
  rw [cinf_fixed_upper_sharp]
  unfold alpha beta
  rw [measureReal_eq_zero_iff,measureReal_eq_zero_iff]

theorem variance_bound_literal (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) :
    P.s*M P/ell P*(∫ t,(t-(∫ x,x ∂probability P))^2 ∂probability P) ≤
      D P f-lower P := by
  have hh := lower_variance_correction P f hf
  rw [variance_probability_normalization] at hh
  convert hh using 1
  ring

-- The twice-differentiable class is an intermediate class, including the
-- exact analytic approximants; the same envelopes therefore hold there too.
def TwiceAdmissible (P : Data) (f : ℝ→ℝ) : Prop :=
  Admissible P f ∧ DifferentiableOn ℝ (derivWithin f (I P)) (I P)
def twiceDRange (P : Data) : Set ℝ :=
  {d | ∃ f : ℝ→ℝ,TwiceAdmissible P f ∧ D P f=d}
def twiceSRange (P : Data) : Set ℝ :=
  {r | ∃ f : ℝ→ℝ,TwiceAdmissible P f ∧ U P f-D P f=r}

theorem cinf_imp_twice (P : Data) {f : ℝ→ℝ} (hf : CInfAdmissible P f) :
    TwiceAdmissible P f := by
  have hd := (contDiffOn_infty_iff_derivWithin (I_unique P)).mp hf.2
  exact ⟨hf.1,hd.2.differentiableOn (by simp)⟩

theorem twice_integrator_envelopes (P : Data) :
    closure (twiceDRange P)=H P '' I P ∧
    sInf (twiceSRange P)=P.s/ell P*sInf (numeratorG P '' Z P) := by
  constructor
  · apply le_antisymm
    · exact closure_minimal (fun d ⟨f,hf,he⟩=>he ▸ D_in_H_range P f hf.1) (H_range_closed P)
    · rw [←cinf_D_closure]
      apply closure_mono
      rintro d ⟨f,hf,he⟩
      exact ⟨f,cinf_imp_twice P hf,he⟩
  · have hsub : sRange P true ⊆ twiceSRange P := by
      rintro r ⟨f,hf,hsm,he⟩
      exact ⟨f,cinf_imp_twice P (analytic_imp_cinf P (hsm rfl)),he⟩
    have hsuper : twiceSRange P⊆sRange P false := by
      rintro r ⟨f,hf,he⟩
      exact ⟨f,hf.1,by simp,he⟩
    have hne := (sRange_nonempty P true).mono hsub
    have hb := (surplus_range_bddBelow P false).mono hsuper
    have hlo := csInf_le_csInf (surplus_range_bddBelow P false) hne hsuper
    have hhi := csInf_le_csInf hb (sRange_nonempty P true) hsub
    rw [upper_surplus_infimum_literal] at hlo hhi
    exact le_antisymm hhi hlo

-- Literal source Corollary 1, for an arbitrary nondecreasing u, with its
-- Riemann–Stieltjes integral represented by the checked measure uMeasure.
theorem arbitrary_cor1_bounds (P : Data) (u : ℝ→ℝ) (hu : MonotoneOn u (I P))
    (hm : u P.a<u P.b) {f : ℝ→ℝ} (hf : Admissible P f) :
    -P.s*ell P*(u P.b-u P.a)/2+
      P.s/ell P*(∫ t in P.a..P.b,u t*(2*t-(P.a+P.b))) ≤
        D (dataOfIntegrator P u hu hm) f ∧
      D (dataOfIntegrator P u hu hm) f ≤ U (dataOfIntegrator P u hu hm) f := by
  rw [← arbitrary_lower_formula P u hu hm]
  exact original_bounds _ f hf

-- For sharpness of the source's Corollary 2 it suffices to use the actual
-- analytic test functions; the printed second derivative upper expression
-- is exactly the same bound on these tests, by checked integration by parts.
theorem arbitrary_cor2_analytic_bounds (P : Data) (u : ℝ→ℝ) (hu : MonotoneOn u (I P))
    (hm : u P.a<u P.b) {f : ℝ→ℝ} (hf : Admissible P f) (hsm : ContDiff ℝ ⊤ f) :
    -P.s*ell P*(u P.b-u P.a)/2+
      P.s/ell P*(∫ t in P.a..P.b,u t*(2*t-(P.a+P.b))) ≤
        D (dataOfIntegrator P u hu hm) f ∧
      D (dataOfIntegrator P u hu hm) f ≤ ell P/2*P.s*(u P.b-u P.a) -
      (∫ t in P.a..P.b,u t*(deriv f t+(t-mid P)*deriv (deriv f) t)) := by
  rw [← arbitrary_lower_formula P u hu hm,←arbitrary_upper46_formula P u hu hm hf hsm]
  exact original_bounds _ f hf

-- Explicit input and output declarations for independent statement audit.
#check fixed_integrator_envelopes
#check fixed_integrator_envelopes_CInfinity
#check twice_integrator_envelopes
#check lower_sharp_dirac
#check lower_sharp_dirac_CInfinity
#check upper_sharp_atoms
#check upper_sharp_atoms_CInfinity
#check variance_bound_literal
#check endpoint_correction_optimal
#check cinf_endpoint_optimal
#check variance_coefficient_optimal
#check cinf_variance_optimal
#check historical_nonzero_sharpness
#check historical_cor1_cor2_lower
#check historical_cor1_cor2_upper
#check smooth_integrator_lower_sharp
#check smooth_integrator_upper_sharp
#check arbitrary_original_RS
#check arbitrary_cor1_bounds
#check arbitrary_cor2_analytic_bounds
#check smooth_density_converse

#print axioms fixed_integrator_envelopes
#print axioms fixed_integrator_envelopes_CInfinity
#print axioms twice_integrator_envelopes
#print axioms lower_sharp_dirac
#print axioms lower_sharp_dirac_CInfinity
#print axioms upper_sharp_atoms
#print axioms upper_sharp_atoms_CInfinity
#print axioms variance_bound_literal
#print axioms upper_endpoint_correction
#print axioms endpoint_correction_optimal
#print axioms cinf_endpoint_optimal
#print axioms variance_coefficient_optimal
#print axioms cinf_variance_optimal
#print axioms historical_nonzero_sharpness
#print axioms historical_cor1_cor2_lower
#print axioms historical_cor1_cor2_upper
#print axioms smooth_integrator_lower_sharp
#print axioms smooth_integrator_upper_sharp
#print axioms arbitrary_original_RS
#print axioms arbitrary_cor1_bounds
#print axioms arbitrary_cor2_analytic_bounds
#print axioms cumulative_RiemannStieltjes
#print axioms arbitrary_RiemannStieltjes
#print axioms HasRSIntegral_unique
#print axioms HasRSIntegralFor_unique
#print axioms smooth_density_converse
#print axioms curvature_representation
#print axioms derivative_representation
#print axioms D_representation
#print axioms upper_surplus_representation
#print axioms zero_slopes_constant

end KDC
