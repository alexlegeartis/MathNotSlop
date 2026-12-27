import BarNatan.Elementary
import BarNatan.Parity

/-! Main results for Dror Bar-Natan's August 2011 two-equation problem. -/
namespace BarNatan

/-- Both printed equations on their respective domains, global real analyticity,
the source constants, and failure of exchange even on a dense regular set. -/
theorem elementary : Solution a₀ b₀ ∧ Initial a₀ b₀ ∧ ¬ Exchange a₀ b₀ ∧
    Dense {z | Regular a₀ b₀ z ∧ b₀ z ≠ 1/2 + a₀ z.swap} := by
  rw [a₀_eq, b₀_eq]
  exact ⟨elementary_solution, initial_family analytic_zero rfl, not_exchange, dense_failure⟩

/-- The initial constants alone do not force uniqueness. -/
theorem nonunique_fixed :
    ¬ ∃! p : Fn × Fn, Solution p.1 p.2 ∧ Initial p.1 p.2 := by
  rintro ⟨p, _, h⟩
  have he (η : ℝ) : (f12 (perturb η), f21 (perturb η)) = p := h _ (same_constants η)
  exact zero_ne_one (distinct ((he 0).trans (he 1).symm))

#print axioms elementary
#print axioms solution_iff
#print axioms classification
#print axioms parameter_family
#print axioms family_parameter
#print axioms same_constants
#print axioms distinct
#print axioms nonunique_fixed
#print axioms unique_scalar
#print axioms unique_exchange
#print axioms Solution.parity
#print axioms Solution.exchange_iff_parity
#print axioms Solution.initial_of_exchange

end BarNatan
