import Classify
import ModelEquiv
import GlobalTotal

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology
namespace Lauritzen

-- Extreme points in the literal model with the full n-dimensional
-- conditional distribution, not an abstract list of possible limits.
def FullExtreme (P:Law) : Prop := FullMember P ∧ ∀ Q R:Law, FullMember Q → FullMember R →
  ∀ a:ℝ,0<a → a<1 → P=ENNReal.ofReal a • Q+ENNReal.ofReal (1-a) • R → Q=P ∧ R=P
lemma full_extreme_equiv (P:Law) : FullExtreme P ↔ Extreme P := by
  constructor
  · intro h
    refine ⟨(model_equiv P).mp h.1,?_⟩
    intro Q R hQ hR a ha ha' H
    exact h.2 Q R ((model_equiv Q).mpr hQ) ((model_equiv R).mpr hR) a ha ha' H
  · intro h
    refine ⟨(model_equiv P).mpr h.1,?_⟩
    intro Q R hQ hR a ha ha' H
    exact h.2 Q R ((model_equiv Q).mp hQ) ((model_equiv R).mp hR) a ha ha' H

-- Lauritzen (1980), p.10, and (1988), Example 9.20 p.126, exact answer.
-- Existence of independent Poisson products and previously established
-- boundary convergence/list extremality are explicit known inputs. The
-- only further external analytic inputs are the two classical Fourier
-- identities (see CROSSWALK.md for precise locators and scope).
theorem lauritzen_question (exist:ProductExistencePrior) (boundary:BoundaryPrior)
    (listed:ListedPrior) (inv:ProductInversionPrior) (gauss:GaussianTransformPrior) (P:Law) :
    FullExtreme P ↔ (∃ (θ:ℝ) (hθ:1≤θ),P=productLaw exist θ (by linarith)) ∨
      ∃ y:ℕ,P=finiteLaw exist y := by
  rw [full_extreme_equiv]
  exact complete_classification exist boundary listed inv gauss P

#print axioms lauritzen_question
#print axioms complete_classification
#print axioms extreme_exhaustion
#print axioms uniform_local_limit
#print axioms l1_error_limit
#print axioms tilted_ratio_limit
#print axioms finite_conditioned
#print axioms any_subcritical_parameter
#print axioms finiteLaw_zero
#print axioms totalExact_iff
#print axioms model_equiv
#print axioms kernel_full_formula
#print axioms productAtom_is_product
#print axioms prefix_unique
end Lauritzen
