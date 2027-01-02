import Model
import Uniform
noncomputable section
open Set Filter Topology
namespace MP
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
/-- Full Jung-gap assertion for the actual norm on ℓ² × ℝ.
The two inputs are precisely ordinary Hilbert ultrapowers and weak compactness in a Hilbert space.
Theorem also gives a uniform common radius bound, not only individual strictness. -/
theorem full_jung (T : HilbertUltra (hyperfilter ℕ) H0 K) (wcK : WeakCompactness K) :
    UniformStrict basis ∧ absJung basis < 2 ∧ selfJung basis = 2 := by
  have hu := uniform_strict T basis_orth wcK Nat.hyperfilter_le_atTop
  obtain ⟨r,hr,h⟩ := hu
  exact ⟨⟨r,hr,h⟩,absJung_lt_of_uniform basis_orth hr h,self_jung⟩
end MP
#print axioms MP.N_eq_zero
#print axioms MP.N_smul
#print axioms MP.N_lower
#print axioms MP.N_upper
#print axioms MP.Hull_diam
#print axioms MP.pad_gt
#print axioms MP.small_rank
#print axioms MP.coord_cofinite
#print axioms MP.fresh_coord
#print axioms MP.replace_gain
#print axioms MP.good_center
#print axioms MP.saturates_all
#print axioms MP.finite_witness
#print axioms MP.negative_net
#print axioms MP.not_bad_radius
#print axioms MP.strict_center
#print axioms MP.Cspike_self
#print axioms MP.outside_center_all
#print axioms MP.G_radius
#print axioms MP.selfJung_eq_two
#print axioms MP.no_complete_diametral
#print axioms MP.maximal_diametral
#print axioms MP.maximal_not_complete
#print axioms MP.basis_orth
#print axioms MP.concreteNorm
#print axioms MP.concreteNorm_eq
#print axioms MP.norm_equiv
#print axioms MP.real_homog
#print axioms MP.original_questions
#print axioms MP.self_jung
#print axioms MP.spike_distances
#print axioms MP.spike_weak
#print axioms MP.full_C_outside_center
#print axioms MP.uLim_tendsto
#print axioms MP.ultra_orthonormal
#print axioms MP.ultra_infinite
#print axioms MP.F_lim_lift
#print axioms MP.F_lim_lower
#print axioms MP.W_lim
#print axioms MP.N_diff_lim
#print axioms MP.uniform_strict
#print axioms MP.absJung_lt_of_uniform
#print axioms MP.full_jung
