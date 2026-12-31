import Curvature
import Kernels
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Topology Interval
namespace KDC

noncomputable def C (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) :=
  f P.a - P.s*absAvg (eta P f hf) P.a

theorem derivative_representation (P : Data) (f : ℝ→ℝ) (hf : Admissible P f)
    {t : ℝ} (ht : t∈I P) :
    derivWithin f (I P) t = P.s*(∫ z,signK t z ∂eta P f hf) := by
  rw [signK_integral,eta_cdf]
  unfold cdf
  rw [clippedDeriv_eq P f ht]
  field_simp [ne_of_gt P.hs]
  <;> ring

theorem curvature_representation (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) :
    ∀ t∈I P,f t = C P f hf+P.s*absAvg (eta P f hf) t := by
  let g : ℝ→ℝ := fun t=>C P f hf+P.s*absAvg (eta P f hf) t
  have hd (t : ℝ) (ht : t∈I P) :
      HasDerivWithinAt g (derivWithin f (I P) t) (I P) t := by
    have hh := ((absAvg_hasDeriv P (eta_carried P f hf) t).const_mul P.s).const_add (C P f hf)
    rw [derivative_representation P f hf ht,signK_integral]
    exact hh.hasDerivWithinAt
  have hg : DifferentiableOn ℝ g (I P) := fun t ht=>(hd t ht).differentiableWithinAt
  have hde : EqOn (derivWithin f (I P)) (derivWithin g (I P)) (Ico P.a P.b) :=
    fun t ht=>((hd t (mem_Icc_of_Ico ht)).derivWithin (I_unique P t (mem_Icc_of_Ico ht))).symm
  have ha : f P.a = g P.a := by unfold g C; ring
  exact eq_of_derivWithin_eq hf.2.1 hg hde ha

theorem integral_f_curvature (P : Data) (f : ℝ→ℝ) (hf : Admissible P f)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ t∂μ,t∈I P) :
    (∫ t,f t ∂μ)=μ.real univ*C P f hf+P.s*(∫ z,∫ t,|t-z| ∂μ ∂eta P f hf) := by
  rw [carried_integral_congr hμ (curvature_representation P f hf)]
  have hi : Integrable (absAvg (eta P f hf)) μ := carried_continuous_integrable P.hab.le hμ
    (absAvg_continuous P (eta_carried P f hf)).continuousOn
  rw [integral_add (integrable_const _) (hi.const_mul _),integral_const_mass,integral_const_mul]
  unfold absAvg
  rw [integral_integral_swap (abs_prod_integrable P hμ (eta_carried P f hf))]

theorem D_representation (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) :
    D P f = ∫ z,H P z ∂eta P f hf := by
  unfold D
  rw [integral_f_curvature P f hf (I_carried P),integral_f_curvature P f hf (lam_carried P),lam_mass]
  have hl : (∫ z, ∫ t, |t-z| ∂lam P ∂eta P f hf)=ell P*(∫ z,hfun P z ∂eta P f hf) := by
    rw [carried_integral_congr (eta_carried P f hf) (fun z hz=>abs_average P hz),integral_const_mul]
  rw [hl]
  let μ := eta P f hf
  have h1 : Integrable (fun z=>∫ t,|t-z| ∂P.ν) μ :=
    (abs_prod_integrable P (I_carried P) (eta_carried P f hf)).integral_prod_right
  have h2 : Integrable (hfun P) μ :=
    carried_continuous_integrable P.hab.le (eta_carried P f hf) (by unfold hfun; fun_prop)
  unfold H
  rw [integral_const_mul,integral_sub h1 (h2.const_mul _),integral_const_mul]
  unfold M
  field_simp [ne_of_gt (ell_pos P)]
  <;> ring

#print axioms curvature_representation
#print axioms D_representation
end KDC
