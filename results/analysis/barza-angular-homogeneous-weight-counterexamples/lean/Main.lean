import WeightCompletion
import Closed
open MeasureTheory Set
open scoped ENNReal NNReal
namespace Barza
noncomputable section

/-- The complete finite family in the literal source notation, including the
embedding conclusion via the established all-domain source criterion Eq.(2).
No other external mathematical result is assumed here. -/
theorem main_finite (prior:BarzaCompletedDomainPrior) {p q L:ℝ} (hp:0<p) (hpq:p≤q) (hL:0≤L) :
  ∃ M:ℝ,1≤M ∧
    Weight (uM (q/p) M) ∧ Weight (vM M) ∧
    LocallyIntegrableOn (uM (q/p) M) closedQ ∧ LocallyIntegrableOn (vM M) closedQ ∧
    Homogeneous (uM (q/p) M) (2*(q/p-1)) ∧ Homogeneous (vM M) 0 ∧
    -2<2*(q/p-1) ∧ (2*(q/p-1)+2)/q=(0+2)/p ∧
    AngularData (uM (q/p) M) (vM M) 0 ∧
    A2 (uM (q/p) M) (vM M) p q ≤ C2 (uM (q/p) M) (vM M) p q ∧
    C2 (uM (q/p) M) (vM M) p q ≤ ENNReal.ofReal ((K (q/p))^(1/q)) ∧
    Embedding (uM (q/p) M) (vM M) p q (ENNReal.ofReal ((K (q/p))^(1/q))) ∧
    sourceA (uM (q/p) M) (vM M) (2*(q/p-1)) 0 p q ≠ ∞ ∧
    ENNReal.ofReal L < sourceA (uM (q/p) M) (vM M) (2*(q/p-1)) 0 p q := by
  obtain ⟨M,hM,hu,hv,hui,hvi,hh,hh',ha,sc,hd,hA,hC,hfin,hbig⟩:=source_finite_counterexamples hp hpq hL
  exact ⟨M,hM,hu,hv,hui,hvi,hh,hh',ha,sc,hd,hA,hC,(eq2_from_all (eq2_from_completed prior) _ _ _ _ _ hu hv hp hpq ENNReal.ofReal_ne_top).mp hC,hfin,hbig⟩

/-- One fixed degree-zero pair: the literal angular criterion is infinite but
all decreasing-function weighted norm inequalities hold with C=2. -/
theorem main_infinite (prior:BarzaCompletedDomainPrior) :
    Weight (uPhi stair) ∧ Weight (vPhi stair) ∧
    LocallyIntegrableOn (uPhi stair) closedQ ∧ LocallyIntegrableOn (vPhi stair) closedQ ∧
    (∀ z:Point,0<uPhi stair z ∧ 0<vPhi stair z) ∧
    Homogeneous (uPhi stair) 0 ∧ Homogeneous (vPhi stair) 0 ∧
    AngularData (uPhi stair) (vPhi stair) 0 ∧
    A2 (uPhi stair) (vPhi stair) 1 1≤C2 (uPhi stair) (vPhi stair) 1 1 ∧
    C2 (uPhi stair) (vPhi stair) 1 1≤2 ∧
    Embedding (uPhi stair) (vPhi stair) 1 1 2 ∧
    sourceA (uPhi stair) (vPhi stair) 0 0 1 1=∞ := by
  obtain ⟨hu,hv,hui,hvi,hpos,hh,hh',hd,hA,hC,hinf⟩:=source_infinite_counterexample
  exact ⟨hu,hv,hui,hvi,hpos,hh,hh',hd,hA,hC,(eq2_from_all (eq2_from_completed prior) _ _ _ _ _ hu hv one_pos le_rfl (by norm_num)).mp hC,hinf⟩

end
end Barza

-- A: the original novel angular counterexamples with exact measure integrals.
#print axioms Barza.source_finite_counterexamples
#print axioms Barza.source_infinite_counterexample
#print axioms Barza.uM_angular_data
#print axioms Barza.stair_angular_data
#print axioms Barza.massBound
#print axioms Barza.stair_C2_bound
#print axioms Barza.Weight.locally_integrable
#print axioms Barza.source_closed_rectangles
#print axioms Barza.height_eq_rect
#print axioms Barza.bounded_all_equiv
#print axioms Barza.eq6_diagnostic
-- B: the established published theorem inputs are ordinary hypotheses, not axioms.
#print axioms Barza.eq2_from_all
#print axioms Barza.main_finite
#print axioms Barza.main_infinite
#print axioms Barza.source_rectangle_comparison

#print axioms Barza.completed_domain_representative
#print axioms Barza.all_completed_domain_bound
#print axioms Barza.homogeneous_borel_rep
#print axioms Barza.source_rectangle_completed
#print axioms Barza.eq2_from_completed

#print axioms Barza.completed_C2_sup
