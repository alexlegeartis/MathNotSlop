import Calc
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
namespace BrownVertex
open Set MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal NNReal
def coord (p : Pt) (i : Fin 3) : ℝ := ![rr p,xx p,yy p] i
/-- A common realization of ordinary three-dimensional Brownian motion at each starting point.
The independent standard real Brownian coordinates are expressed using Mathlib's IsBrownianReal. -/
structure BrownianFamily (Ω : Type*) [MeasurableSpace Ω] where
  μ : Pt → Measure Ω
  prob : ∀ p, IsProbabilityMeasure (μ p)
  path : Pt → NNReal → Ω → Pt
  coords : ∀ p i, IsBrownianReal (fun t ω => coord (path p t ω) i - coord p i) (μ p)
  indep : ∀ p, iIndepFun (fun (i : Fin 3) (ω : Ω) (t : NNReal) =>
    coord (path p t ω) i - coord p i) (μ p)
variable {Ω : Type*} [MeasurableSpace Ω]
variable (M : BrownianFamily Ω)
noncomputable def τ (p : Pt) (S : Set Pt) (ω : Ω) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ M.path p (Real.toNNReal t) ω ∉ S}
noncomputable def endPoint (p : Pt) (S : Set Pt) (ω : Ω) : Pt :=
  M.path p (Real.toNNReal (τ M p S ω)) ω
noncomputable def exitLaw (p : Pt) (S : Set Pt) : Measure Pt :=
  Measure.map (endPoint M p S) (M.μ p)
noncomputable def occ (p : Pt) (S : Set Pt) : Measure Pt :=
  Measure.map (fun v : Ω × ℝ => M.path p (Real.toNNReal v.2) v.1)
    (((M.μ p).prod volume).restrict {v | 0 ≤ v.2 ∧ v.2 < τ M p S v.1})
/-- Standard exit/occupation consequences of continuity, bounded-domain exit integrability and
Dynkin's formula. These hypotheses are for ALL relatively compact open subsets of ordinary
Euclidean three-space; no cone, sampler, or target function occurs in this external interface. -/
structure ExitFacts : Prop where
  exit_prob : ∀ p S, IsOpen S → IsCompact (closure S) → p ∈ S →
    IsProbabilityMeasure (exitLaw M p S)
  exit_frontier : ∀ p S, IsOpen S → IsCompact (closure S) → p ∈ S →
    ∀ᵐ z ∂exitLaw M p S, z ∈ frontier S
  occ_finite : ∀ p S, IsOpen S → IsCompact (closure S) → p ∈ S →
    IsFiniteMeasure (occ M p S)
  occ_inside : ∀ p S, IsOpen S → IsCompact (closure S) → p ∈ S →
    ∀ᵐ z ∂occ M p S, z ∈ S
  occ_mono : ∀ p S T, IsOpen S → IsOpen T → IsCompact (closure S) →
    IsCompact (closure T) → p ∈ S → S ⊆ T → occ M p S ≤ occ M p T
  dynkin : ∀ p S W (f : Pt → ℝ), IsOpen S → IsCompact (closure S) → p ∈ S →
    IsOpen W → closure S ⊆ W → ContDiffOn ℝ 2 f W →
    Integrable f (exitLaw M p S) ∧ Integrable (lap f) (occ M p S) ∧
    (∫ z, f z ∂exitLaw M p S) = f p + (∫ z, lap f z ∂occ M p S)/2
lemma D_cmp {d : ℝ} (hd : 0 ≤ d) (q : Bool) : IsCompact (closure (D d q)) :=
  (C_compact hd q).of_isClosed_subset isClosed_closure (closure_sub d q)
lemma D_pos {d : ℝ} (hd : 0 < d) (q : Bool) : closure (D d q) ⊆ {p | 0 < rr p} :=
  fun p hp => hd.trans_le (closure_sub d q hp).1
end BrownVertex
