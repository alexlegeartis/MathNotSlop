import Original
import WeakBall
open Set Submodule
namespace Fonf
-- Every hypothesized standard input has now been discharged in the
-- checked module WeakBall. The complete result is unconditional.
theorem fonf_counterexample : ∃ l : H2→ₗ[ℝ]ℝ,Counterexample l :=
  exact_fonf_counterexample H2_weak_compactness

#print Counterexample
#print Attaining
#print ContinuouslyAttaining
#print FonfWitness
#print axioms fonf_counterexample
#print axioms H2_weak_compactness
#print axioms support_span_of_difference_closed
#print axioms simultaneous_hyperplane
#print axioms H2_rank
#print axioms hyperplane_selection
#print axioms every_W_attains
end Fonf
