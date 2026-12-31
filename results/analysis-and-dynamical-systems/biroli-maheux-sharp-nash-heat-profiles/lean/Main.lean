import GroundTransfer
open Real Filter Set MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace BM
theorem final_atomic_endpoint (K : FinalBackground) (a : ℝ) (ha : 0<a) :
    ∃ M : FormModel ℕ, M.μ=atomMeasure ∧ Ultracontractive M ∧ SharpNash a (modelNash M) ∧
      Tendsto (fun t : ℝ => Real.log (Real.log (modelHeat M t))/(2*t)^(-a⁻¹)) (𝓝[>]0) (𝓝 1) :=
  exact_atomic_limit_literal (finalInputs K) a ha

theorem final_product_endpoint (K : FinalBackground) (a : ℝ) (ha : 1<a) :
    ∃ M : FormModel Omega, M.μ=K.coins.μ ∧ Ultracontractive M ∧ ModelConservative M ∧ SharpNash a (modelNash M) ∧
      Tendsto (fun t : ℝ => Real.log (Real.log (modelHeat M t))/(prodAlpha a*(2*a*t)^(-(a-1)⁻¹)))
        (𝓝[>]0) (𝓝 1) :=
  exact_product_limit_literal (finalInputs K) a ha

theorem final_H0_lower (K : FinalBackground) :
    ∃ c>0, ∃ d>0, ∀ᶠ t : ℝ in 𝓝[>]0, c*Real.exp (d/t)≤H0 t :=
  H0_source_lower (finalInputs K)

theorem final_attainable (K : FinalBackground) (D : DirectSumFacts) (a γ : ℝ)
    (ha : 0<a) (hγ : 0<γ) (hlo : a⁻¹≤γ) (hhi : 1<a → γ≤(a-1)⁻¹) :
    ∃ M : FormModel (Sum ℕ Omega), Ultracontractive M ∧ SharpNash a (modelNash M) ∧ SharpDoubleOrder γ (modelHeat M) :=
  full_attainable (finalInputs K) D a γ ha hγ hlo hhi

theorem final_slow_all_times (K : FinalBackground) (a : ℝ) (ha : 0<a) (ha' : a<1) :
    ∃ M : FormModel Omega, ModelConservative M ∧ SharpNash a (modelNash M) ∧
      ∀ t>0, ¬BddAbove (modelHeatSet M t) :=
  slow_all_times_below_one (finalInputs K) a ha ha'

theorem final_slow_borderline (K : FinalBackground) :
    ∃ M : FormModel Omega, ModelConservative M ∧ SharpNash 1 (modelNash M) ∧
      ∀ t>0, t≤1/2 → ¬BddAbove (modelHeatSet M t) :=
  slow_borderline (finalInputs K)
end BM

#check BM.FinalBackground
#check BM.GroundBackground
#check BM.CoulhonFacts
#check BM.DirectSumFacts
#check BM.FormModel
#check BM.modelNash
#check BM.modelHeat
#check BM.H0
#check BM.final_question_iii
#check BM.final_question_iv
#check BM.final_question_v
#check BM.final_question_H0
#check BM.final_atomic_endpoint
#check BM.final_product_endpoint
#check BM.final_H0_lower
#check BM.attainable_necessary
#check BM.final_attainable
#check BM.final_slow_all_times
#check BM.final_slow_borderline
#print axioms BM.U_deriv
#print axioms BM.U1_deriv
#print axioms BM.potential_eq
#print axioms BM.G_center
#print axioms BM.G_max
#print axioms BM.P_upper
#print axioms BM.Y_close
#print axioms BM.window_lower
#print axioms BM.H_upper
#print axioms BM.H_lower
#print axioms BM.H0_asymptotic
#print axioms BM.atomic_split
#print axioms BM.atom_test
#print axioms BM.atomicNash_bounds
#print axioms BM.diag_action_summable
#print axioms BM.diag_heat_exact
#print axioms BM.diag_loglog_limit
#print axioms BM.cube_column
#print axioms BM.cube_action_bound
#print axioms BM.cube_heat_exact
#print axioms BM.power_peak
#print axioms BM.prod_scaled_peak
#print axioms BM.prod_series_bound
#print axioms BM.prod_series_lower
#print axioms BM.product_heat_exact
#print axioms BM.prod_loglog_limit
#print axioms BM.bit_entropy_bounds
#print axioms BM.fiber_entropy_integral
#print axioms BM.product_entropy_split
#print axioms BM.testP_var
#print axioms BM.testP_energy
#print axioms BM.productNash_bounds
#print axioms BM.atomic_model_nash
#print axioms BM.atomic_model_heat_any
#print axioms BM.coin_model_nash
#print axioms BM.coin_model_heat_any
#print axioms BM.inverse_heat_transfer
#print axioms BM.atomic_actual
#print axioms BM.product_actual
#print axioms BM.cube_moment_unbounded
#print axioms BM.coin_model_not_bdd
#print axioms BM.sum_heat
#print axioms BM.sum_nash
#print axioms BM.nash_exponent_le
#print axioms BM.heat_exponent_le
#print axioms BM.attainable_necessary
#print axioms BM.attainable_sufficient
#print axioms BM.geometric_weight_sum
#print axioms BM.atomic_weight_sum
#print axioms BM.derive_translation
#print axioms BM.deriveGroundFacts
#print axioms BM.final_question_iii
#print axioms BM.final_question_iv
#print axioms BM.final_question_v
#print axioms BM.final_question_H0
#print axioms BM.final_atomic_endpoint
#print axioms BM.final_product_endpoint
#print axioms BM.final_H0_lower
#print axioms BM.final_attainable
#print axioms BM.final_slow_all_times
#print axioms BM.final_slow_borderline

