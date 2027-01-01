import Supremum
import Convergence
import BRW

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal MeasureTheory ProbabilityTheory
namespace Branch.RTP
variable {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] (P : RTP (Θ:=Θ) μ)

/-- All conclusions of the pinned general theorem for an actual invariant
RTP, with no external mathematical premise. -/
theorem full_answer (δ : ℝ) (hδ : 0 < δ) (hp : 0 < P.probPositive δ) :
    (∀ᵐ ω ∂μ, (∀ t : ℝ, P.probPositive δ * P.condLaw ω (Ioi t) ≤ P.condLaw ω (Ioi (t+δ))) ∧
      (∀ t : ℝ, 0 < P.condLaw ω (Ioi t)) ∧
      (∀ t : ℝ, P.condLaw ω (Ioc t (t+δ)) ≤ 1-P.probPositive δ) ∧
      (∀ x : ℝ, P.condLaw ω ≠ Measure.dirac x)) ∧
    (¬ ∃ f : Ω→ℝ, Measurable[fullSigma P.innov] f ∧ f =ᵐ[μ] (fun ω => P.Z ω [])) := by
  refine ⟨?_,P.nonendogenous δ hδ hp⟩
  filter_upwards [P.conditional_tail δ,P.conditional_unbounded δ hδ hp] with ω h h'
  exact ⟨h,h'⟩

/-- Literal Aldous--Bandyopadhyay OP49 for every proper real-valued
invariant RTP of (54), with the established finite-endpoint speed
conclusion of Lemma 47 as the single explicit external input. The real
centering γ is the limiting speed by the definition in (54). -/
theorem op49 (prior : P.lemma47) {γ : ℝ}
    (hs : P.source γ) (hf : P.finiteSpeed γ) (hc : P.condition60 γ) :
    ∃ δ > 0, 0 < P.probPositive δ ∧
      (∀ᵐ ω ∂μ, (∀ t : ℝ, P.probPositive δ * P.condLaw ω (Ioi t) ≤ P.condLaw ω (Ioi (t+δ))) ∧
        (∀ t : ℝ, 0 < P.condLaw ω (Ioi t)) ∧
        (∀ t : ℝ, P.condLaw ω (Ioc t (t+δ)) ≤ 1-P.probPositive δ) ∧
        (∀ x : ℝ, P.condLaw ω ≠ Measure.dirac x)) ∧
      (¬ ∃ f : Ω→ℝ, Measurable[fullSigma P.innov] f ∧ f =ᵐ[μ] (fun ω => P.Z ω [])) := by
  obtain ⟨δ,hδ,hp⟩ := P.positive_of_speed prior hs hf hc
  exact ⟨δ,hδ,hp,P.full_answer δ hδ hp⟩

end Branch.RTP

#print axioms Branch.recursion_iff_lub
#print axioms Branch.recursion_of_max
#print axioms Branch.expand
#print axioms Branch.union_prob
#print axioms Branch.history_all
#print axioms Branch.conditional_section
#print axioms Branch.RTP.frontier_law
#print axioms Branch.RTP.product_law
#print axioms Branch.RTP.cut_event
#print axioms Branch.RTP.root_integral
#print axioms Branch.RTP.marginal_tail
#print axioms Branch.RTP.cut_section_bound
#print axioms Branch.RTP.cut_condExp
#print axioms Branch.RTP.full_cond_bound
#print axioms Branch.RTP.condLaw_real_eq
#print axioms Branch.RTP.conditional_tail
#print axioms Branch.RTP.conditional_unbounded
#print axioms Branch.RTP.nonendogenous
#print axioms Branch.RTP.positive_of_speed
#print axioms Branch.RTP.full_answer
#print axioms Branch.RTP.op49
