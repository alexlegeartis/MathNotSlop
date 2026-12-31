import IIDBridge

set_option autoImplicit false
set_option maxHeartbeats 250000
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace Branching
universe u
variable {Ω:Type u} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]

/-- Main theorem of the pinned note. For every supercritical offspring
law with a finite first moment, the literal count of within-row maximal
deviations has a bounded positive exponential moment, uniformly in every
deterministic initial population including zero. The two complete
convergence bounds concern the actual maximal and ratio events, with
the zero state excluded. The constants are chosen before the iid array
and initial population. IIDFacts consists only of the classical bounded
iid Hoeffding and Kolmogorov inequalities. FiniteIIDArray uses only the
conventional finite-dimensional product law for the offspring sample;
IIDBridge derives the full row/future factorization internally. -/
theorem verified_athreya_vidyashankar (A:Offspring) (H:IIDFacts A) (ε:ℝ) (hε:0<ε):
    ∃ θ:ℝ,0<θ ∧ ∃ C:E,C≠⊤ ∧ ∀ (J:FiniteIIDArray A Ω μ) (z:ℕ),
       (∫⁻ ω,extendedExp θ (totalCount A ε J.X z ω) ∂μ)≤2 ∧
       (∑' n:ℕ,μ {ω|markedAt A ε J.X 0 z n ω})≤C ∧
       (∑' n:ℕ,μ {ω|ratioBad A ε J.X z n ω})≤C:=by
  obtain ⟨r,hr,hr2,δ,M,t,hδ,hδt,hM,ht,htt,hgrow,hreward,hbound⟩:=actual_marked_bound A H hε
  let θ:=Real.log (1+t.toReal)
  have hθ:0<θ:=log_pos_weight ht htt
  refine ⟨θ,hθ,2/t,ENNReal.div_ne_top (by norm_num) ht.ne',?_⟩
  intro J z
  let I:=J.toIID
  refine ⟨?_,actual_complete I ε ht htt hbound z,actual_ratio_complete I ε ht htt hbound z⟩
  have he:(fun ω=>extendedExp θ (totalCount A ε J.X z ω))=
      (fun ω=>expOnCount θ (totalCount A ε J.X z ω)):=by
    funext ω
    exact (actual_count_exp_eq A ε J.X z ω hθ).symm
  rw [he]
  exact infinite_exponential I ε ht htt hbound z

/-- The original Remark 2 conjecture with p₀=0, one ancestor, and every
Borel set separated from zero. -/
theorem historical_remark_2 (A:Offspring) (H:IIDFacts A) (J:FiniteIIDArray A Ω μ)
    (hp:A.p 0=0) (ε:ℝ) (hε:0<ε) (S:Set ℝ) (hS:MeasurableSet S)
    (hsep:∀ s∈S,ε≤|s|):
    (∑' n:ℕ,μ {ω|ratio A J.X 1 n ω∈S})<⊤:=
  original_borel A H J.toIID hp ε hε S hS hsep

/-- Extension to conditional probabilities on survival to generation n,
for every positive initial population, with uniform finite sum bound. -/
theorem positive_population_conditional (A:Offspring) (H:IIDFacts A) (J:FiniteIIDArray A Ω μ)
    (ε:ℝ) (hε:0<ε):
    ∃ C:E,C≠⊤ ∧ ∀ z:ℕ,0<z→
      (∑' n:ℕ,μ {ω|ratioBad A ε J.X z n ω}/μ {ω|0<state J.X 0 z n ω})≤C:=
  conditional_complete A H J.toIID ε hε

#print axioms verified_athreya_vidyashankar
#print axioms historical_remark_2
#print axioms positive_population_conditional
end Branching
