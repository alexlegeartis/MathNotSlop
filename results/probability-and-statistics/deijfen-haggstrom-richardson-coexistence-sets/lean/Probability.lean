module
public import Choose
public import Simple
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
@[expose] public section
open scoped ENNReal BigOperators
open MeasureTheory Set Finset Filter
namespace DH

/-- A simple connected bounded-degree undirected graph presented by an
edge set with endpoints. The fields state actual graph hypotheses. -/
structure GraphData where
  V : Type
  E : Type
  lo : E→V
  hi : E→V
  countV : Countable V
  countE : Countable E
  loopless : ∀ e,lo e≠hi e
  simple : ∀ e f, ((lo e=lo f ∧ hi e=hi f) ∨ (lo e=hi f ∧ hi e=lo f)) → e=f
  connected : ∀ v w,Relation.ReflTransGen (fun u v=>∃ e, (lo e=u ∧ hi e=v) ∨ (lo e=v ∧ hi e=u)) v w
  degree : ℕ
  degree_bound : ∀ u,∃ S : Finset V,S.card≤degree ∧ ∀ v,
    (∃ e,(lo e=u ∧ hi e=v) ∨ (lo e=v ∧ hi e=u)) → v∈S

def GraphData.inc (G : GraphData) (e : G.E) (u v : G.V) : Prop :=
  (G.lo e=u ∧ G.hi e=v) ∨ (G.lo e=v ∧ G.hi e=u)
def graphData (L : Segment→ℕ) (hL : ∀ s,2≤L s) : GraphData where
  V := Vertex L
  E := Edge L
  lo := lo
  hi := hi
  countV := graph_countable L
  countE := inferInstance
  loopless := edge_ne hL
  simple := by
    intro e f h
    apply incident_unique hL (u:=lo e) (v:=hi e) (Or.inl ⟨rfl,rfl⟩)
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Or.inl ⟨h₁.symm,h₂.symm⟩
    · exact Or.inr ⟨h₂.symm,h₁.symm⟩
  connected := by
    intro u v
    have hrev : Relation.ReflTransGen (@Adj L) u (.inl (mainTerm 0)) := by
      have h := graph_reach hL u
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ he ih => exact ih.head (adj_symm he)
    exact hrev.trans (graph_reach hL v)
  degree := 3
  degree_bound := by
    intro u
    exact ⟨neighbors hL u,neighbors_card hL u,fun v h=>adj_neighbor hL h⟩

/-- Exact edge-clock semantics for a generic graph; used as the known
Richardson-process construction, never as a particular update lemma. -/
structure ClockRun (G : GraphData) (lam : ℝ) (seed : G.V→Option Bool) (mark : G.E→ℝ) where
  lam_ge : 1≤lam
  seed_finite : {v | seed v≠none}.Finite
  seed_exists : ∃ v,seed v≠none
  positive : ∀ e,0<mark e
  time : G.V→ℝ
  color : G.V→Bool
  nonneg : ∀ v,0≤time v
  seed_time : ∀ v c,seed v=some c→time v=0∧color v=c
  finite_early : ∀ t : ℝ,{v | time v≤t}.Finite
  bound_edge : ∀ e u v,G.inc e u v→time v≤time u+mark e/rate lam (color u)
  pred_edge : ∀ v,seed v=none→∃ e u,G.inc e u v∧color v=color u∧time v=time u+mark e/rate lam (color u)

def ClockRun.BothInfinite {G lam seed mark} (R : ClockRun G lam seed mark) : Prop :=
  {v | R.color v=false}.Infinite ∧ {v | R.color v=true}.Infinite

def clockToRun {L lam} {hL : ∀ s,2≤L s} {seed : Vertex L→Option Bool}
    {mark : Edge L→ℝ} (C : ClockRun (graphData L hL) lam seed mark) : Run L lam where
  rate_ge := C.lam_ge
  seed := seed
  seed_finite := C.seed_finite
  seed_exists := C.seed_exists
  weight := mark
  positive := C.positive
  time := C.time
  color := C.color
  nonneg := C.nonneg
  seed_time := C.seed_time
  finite_early := C.finite_early
  bound_edge := C.bound_edge
  pred_edge := C.pred_edge

/-- The probability-law interface is generic in any graph and any
finite seed set. Finite joint upper tails specify independent Exp(1)
marks; the last two estimates are the ordinary Markov and Chebyshev
consequences (allowing repetitions for the former). -/
structure ClockLaw (G : GraphData) (lam : ℝ) (seed : G.V→Option Bool) where
  Ω : Type
  measurableΩ : MeasurableSpace Ω
  μ : @Measure Ω measurableΩ
  probability : μ univ=1
  mark : Ω→G.E→ℝ
  measurable_mark : ∀ e, @Measurable Ω ℝ measurableΩ _ (fun ω=>mark ω e)
  joint_survival : ∀ (S : Finset G.E) (t : G.E→ℝ), (∀ e∈S,0≤t e) →
    μ {ω | ∀ e∈S,t e<mark ω e}=ENNReal.ofReal (Real.exp (-(∑ e∈S,t e)))
  run : ∀ ω,Option (ClockRun G lam seed (mark ω))
  valid : ∀ᵐ ω ∂μ, ∃ R,run ω=some R
  measurable_color : ∀ v c, @MeasurableSet Ω measurableΩ {ω | ∃ R,run ω=some R ∧ R.color v=c}
  markov : ∀ (I : Type) [Fintype I] (index : I→G.E) (z : ℝ),0<z →
    μ {ω | z<∑ i:I,mark ω (index i)}≤ENNReal.ofReal ((Fintype.card I:ℝ)/z)
  chebyshev : ∀ (I : Type) [Fintype I] (index : I→G.E),Function.Injective index →
    ∀ z : ℝ,0<z →
    μ {ω | z < |(∑ i:I,mark ω (index i))-(Fintype.card I:ℝ)|}≤ENNReal.ofReal ((Fintype.card I:ℝ)/z^2)

def ClockLaw.coexEvent {G lam seed} (C : ClockLaw G lam seed) : Set C.Ω :=
  {ω | ∃ R,C.run ω=some R ∧ R.BothInfinite}

/-- Known existence of the standard nonexplosive edge-mark construction
for every countable simple connected bounded-degree graph. This is
supplied as a typed classical input; no condition on later layers or
on the coexistence set is in the input. -/
abbrev RichardsonConstruction :=
  ∀ (G : GraphData) (lam : ℝ) (seed : G.V→Option Bool),
    1≤lam → {v | seed v≠none}.Finite → (∃ v,seed v≠none) → ClockLaw G lam seed

-- Fix any realization of the known construction.
def Coex (M : RichardsonConstruction) (G : GraphData) : Set ℝ :=
  {lam | ∃ (hl : 1≤lam) (seed : G.V→Option Bool) (hf : {v | seed v≠none}.Finite)
    (he : ∃ v,seed v≠none),0<(M G lam seed hl hf he).μ (M G lam seed hl hf he).coexEvent}

#print axioms DH.graphData
#print axioms DH.clockToRun
end DH
