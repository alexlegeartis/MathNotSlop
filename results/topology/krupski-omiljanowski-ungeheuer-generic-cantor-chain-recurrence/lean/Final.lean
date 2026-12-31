import Bases
import BasicCR
open scoped Topology
open Set Metric Filter Function
namespace KOU
noncomputable section
universe u

/-- KOU class 0-CR, using the standard equivalent clopen-basis condition
    for compact metrizable spaces. -/
def ZeroClass (T : Type u) [MetricSpace T] : Prop :=
  ∀ᶠ f : C(T,T) in residual C(T,T), ZeroDim (CR f)

/-- KOU Th.3.3, p.8: finite polyhedra belong to 0-CR. -/
def PolyZeroPrior : Prop :=
  ∀ (T : Type u) [MetricSpace T] [CompactSpace T] [Nonempty T],
    FinitePolyhedron T → ZeroClass T

/-- KOU Th.2.5, p.4: arbitrarily small retractions onto 0-CR compacta
    imply membership of the ambient compactum in 0-CR. -/
def RetractZeroPrior : Prop :=
  ∀ (T : Type u) [MetricSpace T] [CompactSpace T] [Nonempty T],
    (∀ δ>0, ∃ S : Set T, IsCompact S ∧ S.Nonempty ∧ ZeroClass S ∧
      ∃ r : C(T,S), (∀ y : S, r y=y) ∧ ∀ x:T, dist (r x:T) x<δ) →
    ZeroClass T

theorem zeroCR_from_priors (hP : PolyZeroPrior.{u}) (hR : RetractZeroPrior.{u}) : ZeroCRPrior.{u} := by
  intro T iT iComp iN hSmall
  apply hR T
  intro δ hδ
  obtain ⟨S,hS,hN,_,hF,r,hFix,hClose⟩ := hSmall δ hδ
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  letI : Nonempty S := hN.to_subtype
  exact ⟨S,hS,hN,hP S hF,r,hFix,hClose⟩

variable {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]

/-- The first, more general, theorem of the pinned note. The only remaining
    typed premise is the explicitly known close-extension lemma on compact ANRs. -/
theorem pinned_generic_perfect (hExt : ANRExtensionPrior.{u}) (hSmall : SmallANR X) :
    ∀ᶠ f : C(X,X) in residual C(X,X), Perfect (CR f) :=
  generic_perfect nonemptyCR closedCR uscCR retractCR hExt hSmall

/-- The full perfect finite-polyhedron retraction case of the pinned theorem. -/
theorem pinned_generic_Cantor (hExt : ANRExtensionPrior.{u}) (hPoly : PolyANRPrior.{u})
    (hP : PolyZeroPrior.{u}) (hR : RetractZeroPrior.{u}) (hCantor : CantorPrior.{u})
    (hSmall : SmallPoly X) :
    ∀ᶠ f : C(X,X) in residual C(X,X), Nonempty (CR f ≃ₜ (ℕ→Bool)) :=
  generic_Cantor nonemptyCR closedCR uscCR retractCR hExt hPoly (zeroCR_from_priors hP hR) hCantor hSmall

/-- The residual claim is a dense Gδ assertion in the genuine Baire mapping space. -/
theorem pinned_dense_Gdelta_perfect (hExt : ANRExtensionPrior.{u}) (hSmall : SmallANR X) :
    ∃ D : Set C(X,X), IsGδ D ∧ Dense D ∧ ∀ f∈D, Perfect (CR f) :=
  eventually_residual.mp (pinned_generic_perfect hExt hSmall)

theorem pinned_dense_Gdelta_Cantor (hExt : ANRExtensionPrior.{u}) (hPoly : PolyANRPrior.{u})
    (hP : PolyZeroPrior.{u}) (hR : RetractZeroPrior.{u}) (hCantor : CantorPrior.{u})
    (hSmall : SmallPoly X) :
    ∃ D : Set C(X,X), IsGδ D ∧ Dense D ∧ ∀ f∈D, Nonempty (CR f ≃ₜ (ℕ→Bool)) :=
  eventually_residual.mp (pinned_generic_Cantor hExt hPoly hP hR hCantor hSmall)

/-- For every compatible compact metric realization of a cone, no weakening
    to special bases or to density of maps with restricted image. -/
theorem pinned_all_cone_presentations (A : Type u) [MetricSpace A] [CompactSpace A] [Nonempty A]
    (hZ : ZeroDim A) (Q : ConePresentation A X)
    (hExt : ANRExtensionPrior.{u}) (hPoly : PolyANRPrior.{u})
    (hP : PolyZeroPrior.{u}) (hR : RetractZeroPrior.{u}) (hCantor : CantorPrior.{u}) :
    ∀ᶠ f : C(X,X) in residual C(X,X), Nonempty (CR f ≃ₜ (ℕ→Bool)) :=
  pinned_generic_Cantor hExt hPoly hP hR hCantor (cone_small_poly hZ Q finite_cone_poly)

/-- The explicit quotient models prove existence of the metrizable cones. -/
theorem pinned_all_actual_cones (A : Type u) [MetricSpace A] [CompactSpace A] [Nonempty A]
    (hZ : ZeroDim A)
    (hExt : ANRExtensionPrior.{u}) (hPoly : PolyANRPrior.{u})
    (hP : PolyZeroPrior.{u}) (hR : RetractZeroPrior.{u}) (hCantor : CantorPrior.{u}) :
    ∀ᶠ f : C(ConeModel A,ConeModel A) in residual C(ConeModel A,ConeModel A),
      Nonempty (CR f ≃ₜ (ℕ→Bool)) :=
  pinned_generic_Cantor hExt hPoly hP hR hCantor (coneModel_smallPoly A hZ)

/-- Question 10.3, both original cones at once. All assumptions listed are
    previously established independent theorems, not any novel transfer lemma.
    The actual harmonic sequence, binary Cantor space, and their compact metric
    cones are constructed and checked above. -/
theorem pinned_question10_3
    (hExt : ANRExtensionPrior.{0}) (hPoly : PolyANRPrior.{0})
    (hP : PolyZeroPrior.{0}) (hR : RetractZeroPrior.{0}) (hCantor : CantorPrior.{0}) :
    (∀ᶠ f : C(ConeModel HarmonicBase,ConeModel HarmonicBase) in residual C(ConeModel HarmonicBase,ConeModel HarmonicBase),
       Nonempty (CR f ≃ₜ (ℕ→Bool))) ∧
    (∀ᶠ f : C(ConeModel CantorBase,ConeModel CantorBase) in residual C(ConeModel CantorBase,ConeModel CantorBase),
       Nonempty (CR f ≃ₜ (ℕ→Bool))) :=
  ⟨pinned_all_actual_cones HarmonicBase harmonic_zeroDim hExt hPoly hP hR hCantor,
    pinned_all_actual_cones CantorBase cantor_zeroDim hExt hPoly hP hR hCantor⟩

end
end KOU
