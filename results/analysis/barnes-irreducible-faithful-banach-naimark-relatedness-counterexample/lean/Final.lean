import WienerBase
import Diagonal
import NoRelated
noncomputable section
open scoped lp ContinuousFunctionalCalculus
open Set TopologicalSpace
namespace Barnes

universe u v

-- Exact literal Naimark-relatedness quantifiers. The map into the Hilbert
-- operators needs only to preserve the star for the obstruction; thus no
-- missing nonunital representations or extra continuity assumptions.
def NoNaimarkRelated (w:Wiener) (π:w.A→Op L1):Prop :=
  ∀ (H:Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ:w.A→Op H) (_hs:∀ a,ρ (star a)=star (ρ a))
    (D:Submodule ℂ L1) (V:D→ₗ[ℂ]H)
    (_hc:IsClosed (graphSubmodule D V:Set (L1×H))) (_hd:Dense (D:Set L1))
    (_hr:DenseRange V) (_hi:Function.Injective V)
    (inv:∀ a (x:D),π a (x:L1)∈D),
    (∀ a (x:D),V ⟨π a (x:L1),inv a x⟩=ρ a (V x))→False

lemma graph_forces_unital {X H:Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (G:DenseGraph X H) {S:Op H} (h:G.intertwines 1 S):S=1:=by
  have hh:=DenseGraph.sub h G.one
  rw [sub_self] at hh
  exact sub_eq_zero.mp (G.zero_source hh)

-- The full source answer, with both faithful representations and
-- all actual Banach-* structure contained in Wiener.
def BarnesCounterexample : Prop :=
  ∃ (w:Wiener) (π:w.A→ₐ[ℂ]Op L1) (ρ0:w.A→ₐ[ℂ]Op L2),
    TopologicalSpace.SeparableSpace L1 ∧
    Function.Injective π ∧ Continuous π ∧ RepIrreducible w π ∧
    Function.Injective ρ0 ∧ Continuous ρ0 ∧
    (∀ a,ρ0 (star a)=star (ρ0 a)) ∧
    (∀ a,π a=0 ↔ ρ0 a=0) ∧
    (∀ a:w.A,‖star a‖=‖a‖) ∧ NoNaimarkRelated.{u} w π ∧
    spectrum ℂ (generator w)={z:ℂ|‖z‖≤1} ∧
    (∃ f:w.A,IsSelfAdjoint f ∧ ∃ x∈spectrum ℂ f,Complex.im x≠0) ∧
    (∃ f:w.A,(-1:ℂ)∈spectrum ℂ (star f*f))

theorem barnes_question4_core (hw:WienerPrior) (hr:ReadSource) (hsep:L1Separable)
    (hg:GelfandPrior.{0}) (hcfc:CFCPrior.{u}) : BarnesCounterexample.{u}:=by
  obtain ⟨w⟩:=hw
  obtain ⟨T,ht0,ht,hi,hdec⟩:=read_scaled (readPrior_of_sources hr hsep hg)
  let π := evalAlg w T ht
  let ρ0 := evalAlg w diagOp diag_norm
  refine ⟨w,π,ρ0,hsep,eval_injective w ht (irreducible_injective hi ht0) hdec,
    evalAlg_continuous w T ht,eval_irreducible w ht hi,diag_faithful w,
    evalAlg_continuous w diagOp diag_norm,diag_star w,?_,w.star_norm,?_,
    generator_spectrum w,nonsymmetric_wiener w,nonpositive_star_mul_spectrum w⟩
  · intro a
    have hπ:=eval_injective w ht (irreducible_injective hi ht0) hdec
    have hρ:=diag_faithful w
    constructor
    · intro h
      have ha:a=0:=hπ (h.trans (map_zero π).symm)
      rw [ha,map_zero]
    · intro h
      have ha:a=0:=hρ (h.trans (map_zero ρ0).symm)
      rw [ha,map_zero]
  · intro H _ _ _ ρ hs D V hc hd hR hI inv rel
    letI:=hcfc H
    have hgen:π (generator w)=T:=evalAlg_gen w T ht
    exact not_related_to_star_map w π ρ hs (hgen.symm ▸ hdec) (hgen.symm ▸ ht0)
      D V hc hd hR hI inv rel

-- Final source theorem uses only the independently established algebra,
-- Read existence, Gelfand formula, and self-adjoint functional calculus.
theorem barnes_question4 (hw:WienerBasePrior) (hr:ReadSource)
    (hg:GelfandPrior.{0}) (hcfc:CFCPrior.{u}):BarnesCounterexample.{u}:=
  barnes_question4_core (wienerPrior_of_base hw) hr l1_separable hg hcfc

-- The stronger general obstruction in the literal (possibly unbounded)
-- closed-operator formulation used by the paper.
theorem closed_quasinilpotent_operator {X:Type u} {H:Type v}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [IsometricContinuousFunctionalCalculus ℝ (Op H) IsSelfAdjoint]
    (hg:GelfandPrior.{u}) {T:Op X} {S:Op H}
    (hT:spectralRadius ℂ T=0) (hS:IsSelfAdjoint S)
    (D:Submodule ℂ X) (V:D→ₗ[ℂ]H) (hc:IsClosed (graphSubmodule D V:Set (X×H)))
    (hd:Dense (D:Set X)) (hr:DenseRange V) (hi:Function.Injective V)
    (inv:∀ x:D,T (x:X)∈D) (rel:∀ x:D,V ⟨T (x:X),inv x⟩=S (V x)):T=0∧S=0:=by
  let G:DenseGraph X H:=DenseGraph.ofOperator D V hc hd hr hi
  have Hrel:G.intertwines T S:=ofOperator_intertwines D V hc hd hr hi (T:=T) (S:=S) inv rel
  exact closed_quasinilpotent_intertwining (X:=X) (H:=H) hg G hT hS Hrel

end Barnes
