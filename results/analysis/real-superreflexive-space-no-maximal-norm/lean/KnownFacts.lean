import AbelianBlock
import Restrictions

noncomputable section
namespace MaximalNorm

universe u
open scoped Quaternion
open Topology Set

/-- Literal assumptions in the note, with infinite dimensionality explicit. The
absence of unconditional basic sequences is a standard consequence of HI
(the even/odd spans split an unconditional basic sequence). -/
structure RealHyp (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop where
  sep : TopologicalSpace.SeparableSpace V
  reflexive : Reflexive V
  hi : HI V
  noBasis : NoBasis V
  infDim : ¬FiniteDimensional ℝ V
  noUnc : NoUnconditional (𝕜:=ℝ) (V:=V)

/-- Named preexisting operator-theoretic inputs for an arbitrary real HI space.
No compactness, maximality, or almost-transitivity conclusion occurs in the
bundle. The actual new bridges from these inputs are in the checked modules. -/
structure BaseFacts (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  Z : Type u
  [zAdd : NormedAddCommGroup Z]
  [zSpace : NormedSpace ℂ Z]
  [zComplete : CompleteSpace Z]
  B : Type u
  [bRing : NormedRing B]
  [bAlg : NormedAlgebra ℂ B]
  [bOne : NormOneClass B]
  [bComplete : CompleteSpace B]
  d : ComparisonData V Z B
  cx : ComplexificationRealization d
  hFred : SSParametrix Z
  hBoundary : BoundaryFredholmLaw d
  hFRSpec : FRSpectralLaw Z
  hNoUncZ : NoUnconditional (𝕜:=ℂ) (V:=Z)
  hCircle : SpectrumCircleLaw Z
  hFSZ : FiniteSpectrumLaw (COp Z)
  hFSB : FiniteSpectrumLaw B
  hAFsep : TopologicalSpace.IsSeparable (Approximable : Set (COp Z))
  hFRFin : FRFinitaryLaw V
  hAuto : AutomaticContinuityLaw V
  hSplit : FRDecompositionLaw V
  hBasis : FiniteExtensionBasisLaw V
  hRiesz : RealRieszLaw d cx
attribute [instance] BaseFacts.zAdd BaseFacts.zSpace BaseFacts.zComplete
  BaseFacts.bRing BaseFacts.bAlg BaseFacts.bOne BaseFacts.bComplete

/-- Ordinary inheritance of the real Banach hypotheses by a closed
finite-codimensional summand. Reflexivity and separability pass to closed
subspaces, HI is hereditary, and adding a finite complement preserves bases. -/
def FiniteCodimLaw (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop :=
  RealHyp V → ∀ F H : Submodule ℝ V, IsCompl F H →
    FiniteDimensional ℝ F → IsClosed (H : Set V) → RealHyp H

structure StandardLaws where
  base : ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V],
    RealHyp V → Nonempty (BaseFacts V)
  finiteCodim : ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V],
    FiniteCodimLaw V
  rotate : ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V],
    RotationConstructionLaw V
  complexInherit : ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V],
    ComplexInheritanceLaw V
  complexFR : ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y],
    ComplexCompactLaw Y
  torus : TorusGeometry
  torsion : TorsionGeometry
  finiteInvariant : ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (p : EqNorm V), IsCompact (Isometries p) → FiniteInvariantLaw (Isometries p)
  haar : ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (p : EqNorm V), IsCompact (Isometries p) → HaarProjectionLaw (Isometries p)

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma block_compl {T : Op V} {q : ℍ} (s : SpectralBlock T q) : IsCompl s.F s.H := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hxF hxH
    have hF := s.FF ⟨x,hxF⟩
    have hH := s.FH ⟨x,hxH⟩
    have hh : (⟨x,hxF⟩ : s.F)=0 := hF.symm.trans hH
    exact congrArg Subtype.val hh
  · rw [codisjoint_iff]
    apply top_le_iff.mp ?_
    intro x _
    rw [← s.sum x]
    exact Submodule.add_mem_sup (s.pF x).property (s.pH x).property

lemma canonical_compl {N : Subgroup (G V)} (s : CanonicalSplit N) : IsCompl s.F s.H := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hxF hxH
    have hF := s.FF ⟨x,hxF⟩
    have hH := s.FH ⟨x,hxH⟩
    have hh : (⟨x,hxF⟩ : s.F)=0 := hF.symm.trans hH
    exact congrArg Subtype.val hh
  · rw [codisjoint_iff]
    apply top_le_iff.mp ?_
    intro x _
    rw [← s.sum x]
    exact Submodule.add_mem_sup (s.pF x).property (s.pH x).property

/-- Every closed abelian subgroup on which the quaternion quotient is
injective is compact. This is the new complex-structure application,
not an input to the criterion. -/
theorem abelian_subgroup_compact [CompleteSpace V] (laws : StandardLaws.{u})
    (hyp : RealHyp V) (f : BaseFacts V) (A : Subgroup (G V))
    (hClosed : IsClosed (A : Set (G V)))
    (hComm : ∀ x∈A, ∀ y∈A, x*y=y*x)
    (hInj : Set.InjOn (realVal f.d) (A : Set (G V))) :
    IsCompact (A : Set (G V)) := by
  by_cases h : ∃ g∈A, realVal f.d g ≠ 1 ∧ realVal f.d g ≠ -1
  · obtain ⟨g,hg,hne,hne'⟩ := h
    let T := isoVal referenceNorm g
    let q := realVal f.d g
    obtain ⟨s⟩ := real_spectral_block f.d f.cx f.hRiesz f.hFred f.hBoundary
      f.hFRSpec f.hNoUncZ f.hCircle f.hFSZ g
    have hc : CompleteSpace s.H := s.closedH.completeSpace_coe
    letI : CompleteSpace s.H := hc
    have hHyp : RealHyp s.H := laws.finiteCodim V hyp s.F s.H (block_compl s) s.finF s.closedH
    have hpos := (nonreal_unit q (realVal_unit f.d g) hne hne').1
    let J := complexJ s
    obtain ⟨M⟩ := laws.rotate s.H J (complexJ_involution s (realVal_unit f.d g) hpos)
    obtain ⟨hHI,hRef,hSep,hNo⟩ := laws.complexInherit s.H hHyp.hi hHyp.reflexive hHyp.sep hHyp.noBasis J M
    have hComp := laws.complexFR M.Y hHI hRef hSep hNo
    obtain ⟨K,hK,hKin⟩ := complex_commutant_contained_compact M hComp
    have hCommOp : ∀ a∈A, ∀ x : V, isoVal referenceNorm a (T x)=T (isoVal referenceNorm a x) := by
      intro a ha x
      rw [← iso_action_mul,← iso_action_mul,hComm a ha g hg]
    apply abelian_block_compact s A hClosed hCommOp K hK
    intro a ha
    apply hKin
    · exact commRestricted_mem s.H a (s.invH _ (hCommOp a ha))
        (s.invH _ (hCommOp a⁻¹ (A.inv_mem ha)))
    · exact complexJ_commutes s _ (hCommOp a ha)
  · push_neg at h
    have hmap : Set.MapsTo (realVal f.d) (A : Set (G V)) ({(1:ℍ),-1} : Set ℍ) := by
      intro x hx
      have hh := h x hx
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      by_cases h1 : realVal f.d x=1
      · exact Or.inl h1
      · exact Or.inr (hh h1)
    exact (Set.Finite.of_injOn hmap hInj ((Set.finite_singleton (-1:ℍ)).insert 1)).isCompact

end MaximalNorm

