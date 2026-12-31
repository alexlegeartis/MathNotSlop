import Limit
import UniformProof

noncomputable section
open Filter Topology
namespace StrausWilf

/-- All conclusions of the note, for the actual uniform random operation
on n symbols. Typed premises are only classical generic cumulant
identities, the already-printed Brockwell variance and standard Gaussian
pairing/moment-determinacy theorem. Uniform cylinder probabilities,
motif counting, connected exponent, entire cumulant estimate, and
parity rates are internal verified proofs. -/
theorem straus_wilf_full (cl:CumulantLaws)(br:BrockwellVarianceLaw)(gl:GaussianLimitLaws) :
    (∀ r:ℕ,0<r→∃ C:ℝ,0≤C∧∀ n:ℕ,0<n→|cumulant (@X n) r| ≤C*(n:ℝ)^2) ∧
    (∀ t:ℝ,Tendsto (fun n:ℕ=>cdf (Z n) t) atTop (𝓝 (normalCDF t))) ∧
    (∀ r:ℕ,Tendsto (fun n=>moment (Z n) r) atTop (𝓝 (actualGaussianMoment r))) ∧
    (∀ r:ℕ,Odd r→∃ C:ℝ,0≤C∧∀ n:ℕ,100≤n→|moment (Z n) r| ≤C/(n:ℝ)) ∧
    (∀ r:ℕ,Even r→∃ C:ℝ,0≤C∧∀ n:ℕ,100≤n→
      |moment (Z n) r-actualGaussianMoment r|≤C/(n:ℝ)^2) := by
  exact ⟨cumulant_quadratic uniform_cylinder cl,
    straus_wilf_CLT uniform_cylinder cl br gl,
    actual_moment_convergence uniform_cylinder cl br gl,
    odd_moment_rate uniform_cylinder cl br,
    actual_even_rate uniform_cylinder cl br gl⟩

#print axioms motif_expansion
#print axioms motif_bounds
#print axioms connected_budget
#print axioms uniform_cylinder
#print axioms used_card
#print axioms cumulant_quadratic
#print axioms normalized_cumulant_bound
#print axioms nonpair_excess
#print axioms standardized_moment_rates
#print axioms straus_wilf_CLT
#print axioms actual_moment_convergence
#print axioms odd_moment_rate
#print axioms actual_even_rate
#print axioms straus_wilf_full
end StrausWilf
