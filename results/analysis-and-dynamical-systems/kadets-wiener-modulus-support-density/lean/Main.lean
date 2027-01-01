import Strict
open MeasureTheory Filter Set
namespace KMW
theorem main_density (priorC : RealCantorInput) (priorA : CauchyAnalyticInput)
    (priorB : BernsteinInput) (priorP : PolynomialPeakInput) :
    ∀ b : Coeff, ∀ ε>0, ∃ q : Coeff, ModSupport q ∧ ‖q-b‖<ε :=
  density_from_real_cantor priorC priorA priorB priorP
theorem main_near_identity (priorC : RealCantorInput) (priorA : CauchyAnalyticInput)
    (priorB : BernsteinInput) {ε : ℝ} (hε : 0<ε) :
    ∃ (b : Coeff) (μ : MeasureTheory.Measure Circ) (hμ : MeasureTheory.IsProbabilityMeasure μ),
      ‖b-lp.single 1 0 1‖<ε ∧ Rajchman μ ∧ (∀ z∈disk,‖value b z‖≤1) ∧ (∀ z∈odisk,‖value b z‖<1) ∧
      (∃ E : Set ℂ, IsCompact E ∧ E.Nonempty ∧ (∀ z∈E,‖z‖=1) ∧
        (∀ z∈E,value b z=1) ∧ (∀ᵐ u : Circ ∂μ,(u:ℂ)∈E)) :=
  near_identity_strict priorC priorA priorB hε
end KMW
#print axioms KMW.main_near_identity
#print axioms KMW.main_density
#print axioms KMW.rajchman_mem
#print axioms KMW.support_of_peak
#print axioms KMW.canton_scale
