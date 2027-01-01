import ClassicalResults
import Quantum

namespace ZE
open Set Filter
open scoped BigOperators Topology

/-- Full classical theorem plus the exact spectral density-matrix modulus
    identity. The sole extra input is classical Hermitian LMW on arbitrary
    matrices, used only for the spectral companion. -/
theorem tempesta_full (I:LMWInput) (G:GroupLog) :
    (∀ α:ℝ,0<α → α≠1 → (Stable G α ↔ Tendsto (omega G α) (𝓝[>] (0:ℝ)) (𝓝 0))) ∧
    (∀ α:ℝ,0<α → α<1 →
      (Stable G α ↔ ∃ A:ℝ,1<A ∧ 1<liminf (ratio G A) atTop) ∧
      (Stable G α ↔ 0<liminf (derivativeRatio G) atTop) ∧
      (Stable G α → ∃ C b:ℝ,0<C ∧ 0<b ∧ ∀ t:ℝ,0≤t → t≤1 → omega G α t≤C*t^b) ∧
      (¬Stable G α → FullRange G α) ∧
      (∃ B:ℝ,0<B ∧ ∀ t:ℝ,0<t → t≤smallT α →
        R G (t^α)≤B*omega G α t ∧ omega G α t≤gridConst α*R G (t^α))) ∧
    (∀ α:ℝ,1<α →
      (Stable G α ↔ FiniteEndpoint G) ∧
      (FiniteEndpoint G → Tendsto G.L (𝓝[>] (0:ℝ)) (𝓝 (lower G))) ∧
      (¬FiniteEndpoint G → Tendsto G.L (𝓝[>] (0:ℝ)) atBot) ∧
      (¬Stable G α → FullRange G α) ∧
      (FiniteEndpoint G → ∀ t:ℝ,0≤t →
        Fmod G α t/|lower G|≤omega G α t ∧ omega G α t≤Fmod G α t/|G.L (uniformPower α 2)|)) ∧
    (∀ α t:ℝ,sSup (Qvalues @eig @traceDist G α t)=omega G α t):=
  ⟨fun _ ha0 ha=>stable_iff_modulus_limit G ha0 ha,fun _ ha0 ha1=>low_full G ha0 ha1,
    fun _ ha=>high_full G ha,quantum_modulus I G⟩

#print axioms tempesta_full
#print axioms low_full
#print axioms high_full
#print axioms normalization
#print axioms stable_iff_modulus_limit
#print axioms dilation_liminf
#print axioms derivative_liminf
#print axioms low_modulus_comparison
#print axioms low_failure_full
#print axioms high_mod_comparison
#print axioms high_failure_full
#print axioms lower_tendsto
#print axioms lower_tendsto_atBot
#print axioms log_classification
#print axioms power_classification
#print axioms kani_classification
#print axioms quantum_values
#print axioms quantum_stability
#print axioms quantum_modulus
#print axioms diag_power
#print axioms diag_dist
end ZE
