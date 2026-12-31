import TestFunction

namespace MS
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section

/-- The literal Example 9 model and the complete theorem in the pinned note:
the genuine finite and infinite game values, one common uniform geometric
rate for all histories and the cut-set mass estimate, and the actual
distributional and almost-everywhere derivatives. -/
theorem full_example9 (P : Param) :
    (∀ n x, IsValue (fun p q => expected P p q n [] x (base P)) (v P n x)) ∧
    (∀ x, IsValue (lowerPayoff P x) (w P x)) ∧
    (∀ x pay, Compatible P x pay → IsValue pay (w P x)) ∧
    StrictMonoOn (w P) (Ioo 0 P.R) ∧
    (∀ n, (cuts P n).card≤2*(n+3).choose 3) ∧
    IsProbabilityMeasure (μ P) ∧
    (carrier P).Countable ∧ μ P (carrier P)ᶜ=0 ∧
    (∀ᵐ x ∂(volume : Measure ℝ), HasDerivAt (w P) 0 x) ∧
    (∀ φ : ℝ→ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ x, w P x * deriv φ x) = -(∫ x, φ x ∂ μ P)) ∧
    ∃ m : ℕ, 0<m ∧
      (∀ s opp n h x, run P s opp n h x (active P)≤tailBound m n*active P x) ∧
      (∀ n x, 0≤w P x-v P n x ∧ w P x-v P n x≤tailBound m n) ∧
      (∀ n, μ P (↑(cuts P n) : Set ℝ)ᶜ≤ENNReal.ofReal (massBound m n)) := by
  refine ⟨finite_value P,actual_value P,infinite_value P,strict_increase P,cuts_card P,
    μ_probability P,carrier_countable P,μ_countably_carried P,derivative_zero P,
    distributional_identity P,?_⟩
  obtain ⟨m,hm,hS,herror⟩ := uniform_geometric_error P
  exact ⟨m,hm,fun s opp n h x => (run_survival P s opp n h x).trans (hS s n x),
    herror,fun n => cut_measure_le P m n (herror n)⟩

end
end MS

#check MS.Param
#print axioms MS.Param
#check MS.row_value
#print axioms MS.row_value
#check MS.col_value
#print axioms MS.col_value
#check MS.val_lipschitz
#print axioms MS.val_lipschitz
#check MS.v_profile
#print axioms MS.v_profile
#check MS.v_tendsto_w
#print axioms MS.v_tendsto_w
#check MS.T_fixed
#print axioms MS.T_fixed
#check MS.interior_bounds
#print axioms MS.interior_bounds
#check MS.local_strict
#print axioms MS.local_strict
#check MS.plateau_propagate
#print axioms MS.plateau_propagate
#check MS.dense_nonnegative_circle
#print axioms MS.dense_nonnegative_circle
#check MS.strict_increase
#print axioms MS.strict_increase
#check MS.three_gaps
#print axioms MS.three_gaps
#check MS.E_drift
#print axioms MS.E_drift
#check MS.potential_survival
#print axioms MS.potential_survival
#check MS.S_geometric
#print axioms MS.S_geometric
#check MS.uniform_geometric_error
#print axioms MS.uniform_geometric_error
#check MS.mem_dispSet
#print axioms MS.mem_dispSet
#check MS.cuts_card
#print axioms MS.cuts_card
#check MS.cut_shift
#print axioms MS.cut_shift
#check MS.finite_constant
#print axioms MS.finite_constant
#check MS.μ_probability
#print axioms MS.μ_probability
#check MS.μ_interval_le
#print axioms MS.μ_interval_le
#check MS.cut_measure_le
#print axioms MS.cut_measure_le
#check MS.massBound_tendsto
#print axioms MS.massBound_tendsto
#check MS.carrier_countable
#print axioms MS.carrier_countable
#check MS.μ_countably_carried
#print axioms MS.μ_countably_carried
#check MS.μ_singular
#print axioms MS.μ_singular
#check MS.derivative_zero
#print axioms MS.derivative_zero
#check MS.deriv_zero_ae
#print axioms MS.deriv_zero_ae
#check MS.atomic_main
#print axioms MS.atomic_main
#check MS.run_w
#print axioms MS.run_w
#check MS.run_survival
#print axioms MS.run_survival
#check MS.history_geometric
#print axioms MS.history_geometric
#check MS.finite_row_guarantee
#print axioms MS.finite_row_guarantee
#check MS.finite_col_guarantee
#print axioms MS.finite_col_guarantee
#check MS.finite_value
#print axioms MS.finite_value
#check MS.lowerPayoff_compatible
#print axioms MS.lowerPayoff_compatible
#check MS.infinite_value
#print axioms MS.infinite_value
#check MS.actual_value
#print axioms MS.actual_value
#check MS.duration_bound
#print axioms MS.duration_bound
#check MS.total_duration_bound
#print axioms MS.total_duration_bound
#check MS.μ_Iic
#print axioms MS.μ_Iic
#check MS.value_ae_cdf
#print axioms MS.value_ae_cdf
#check MS.dense_atoms
#print axioms MS.dense_atoms
#check MS.dense_discontinuities
#print axioms MS.dense_discontinuities
#check MS.distributional_identity
#print axioms MS.distributional_identity
#check MS.full_example9
#print axioms MS.full_example9
