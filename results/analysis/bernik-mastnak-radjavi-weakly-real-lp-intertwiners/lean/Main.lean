import Projection
import LpPair
import Transfer
import RealSpectrum
import LpStandard
import GraphForm
namespace BMR
open scoped ENNReal
open Complex
noncomputable section

/-- Odell p.6: real Lp contains an isomorphic Rademacher copy of ℓ². -/
def RademacherInput (p : ℝ≥0∞) [Fact (1≤p)] : Prop :=
  p ≠ ∞ → Embeds (SeqLp 2) (RealLp p)

/-- Odell p.7, fact (i): ℓ² and ℓᵖ are totally incomparable for p≠2. -/
def IncomparabilityInput (p : ℝ≥0∞) [Fact (1≤p)] : Prop :=
  p ≠ ∞ → p ≠ 2 → ¬Embeds (SeqLp 2) (SeqLp p)

structure Counterexample (p : ℝ≥0∞) [Fact (1≤p)] where
  R : Submodule ℝ (ComplexLp p)
  C : Collection (ComplexLp p)
  weakForm : WeakRealForm R
  realType : Nonempty (R ≃L[ℝ] SeqLp p)
  semigroup : IsSemigroup C
  irreducible : Irreducible C
  invariant : InvReal C R
  rankSpectrum : ∀ A∈C, RankLEOne A ∧ RealSpectrum A
  rigid : ∀ S : Submodule ℝ (ComplexLp p), InvReal C S → Separating S →
      (∃ x∈S,x≠0) → ∃ c : ℂ, c≠0 ∧ ∀ x, x∈S ↔ c⁻¹ • x∈R
  noRealIntertwiner : ∀ (T : Operator (ComplexLp p)) (C' : Collection (ComplexLp p)),
      Function.Injective T → IsRealCollection C' → ¬Intertwines C T C'
  noStandardIntertwiner : ∀ (T : Operator (ComplexLp p)), Function.Injective T →
      ¬ InvReal C (imageR T (standardReal (actualCoords p)))

/-- The forward implication of both clauses of Proposition 2.7(2) fails
for each 1≤p<∞, p≠2. The four explicit inputs are established Banach
space results, with the concrete interval/disjoint and kernel
hypotheses proved in Projection.lean. Neither involves weak real forms. -/
theorem bmr_counterexample (p : ℝ≥0∞) [Fact (1≤p)] (hp : p≠∞) (hp₂ : p≠2)
    (O : DisjointProjectionInput p) (OP : OPInput p)
    (Rad : RademacherInput p) (Inc : IncomparabilityInput p) :
    Nonempty (Counterexample p) := by
  obtain ⟨B⟩ := split_data p hp O
  letI : CompleteSpace B.P.ker := B.P.isClosed_ker.completeSpace_coe
  obtain ⟨bio⟩ := OP B.P inferInstance (kernel_separable p hp B.P) B.infinite
  let D := denseMap p bio
  let C₀ := actualCoords p
  let C := splitCoords C₀ B.J B.P B.leftInv
  let R := graphForm C D
  have hR : WeakRealForm R :=
    graph_weak C D (splitCoords_imul C₀ B.J B.P B.leftInv)
      (denseMap_injective p bio) (denseMap_dense p bio)
  let pair := lpProdEquiv p hp
  let eR : R ≃L[ℝ] SeqLp p := (graphIso C D).trans pair
  have hNo : ¬Nonempty (ComplexLp p ≃L[ℝ] SeqLp p) :=
    no_iso_of_coords C₀ (fun h => Inc hp hp₂ (embeds_trans (Rad hp) h))
  have hn : (normalized p 0 0 : RealLp p) ≠ 0 := by
    intro he
    have H := normalized_norm p hp (a:=0) (by norm_num) (by norm_num) 0
    rw [he,norm_zero] at H
    norm_num at H
  letI : Nontrivial (ComplexLp p) := ⟨⟨C₀.coords.symm (normalized p 0 0,0),0,by
    intro he
    have H := congrArg C₀.coords he
    simp only [ContinuousLinearEquiv.apply_symm_apply,map_zero] at H
    exact hn (congrArg Prod.fst H)⟩⟩
  refine ⟨{
    R := R
    C := rankFamily R
    weakForm := hR
    realType := ⟨eR⟩
    semigroup := rankFamily_semigroup R
    irreducible := rankFamily_irreducible hR
    invariant := rankFamily_invariant R
    rankSpectrum := fun A hA => ⟨rankFamily_rank R hA,spectrum_rank_family hA⟩
    rigid := fun S hS hs hn => rankFamily_rigid hR hS hs hn
    noRealIntertwiner := fun T C' ht hr => no_intertwiner hR eR pair hNo T ht C' hr
    noStandardIntertwiner := fun T ht => no_invariant_form hR (standard_real C₀) eR pair hNo T ht }⟩

/-- The second source formulation expressed directly using the real-valued
Lp inclusion, not just an abstract real form. -/
theorem Counterexample.no_standard_image {p : ℝ≥0∞} [Fact (1≤p)]
    (B : Counterexample p) (T : Operator (ComplexLp p)) (ht : Function.Injective T) :
    ¬ (∀ A ∈ B.C, Set.MapsTo A (T '' Set.range (realCast p)) (T '' Set.range (realCast p))) := by
  intro h
  apply B.noStandardIntertwiner T ht
  intro A hA z hz
  change z ∈ T '' (standardReal (actualCoords p) : Set (ComplexLp p)) at hz
  change A z ∈ T '' (standardReal (actualCoords p) : Set (ComplexLp p))
  rw [standard_range p] at hz ⊢
  exact h A hA hz


#print axioms BMR.bmr_counterexample
#print axioms BMR.rankFamily_rigid
#print axioms BMR.graph_weak
#print axioms BMR.graphIso
#print axioms BMR.denseMap_injective
#print axioms BMR.denseMap_dense
#print axioms BMR.split_data
#print axioms BMR.standard_range
#print axioms BMR.Counterexample.no_standard_image
#print axioms BMR.spectrum_rank_family
#print axioms BMR.no_intertwiner
#print axioms BMR.no_invariant_form
end
end BMR
