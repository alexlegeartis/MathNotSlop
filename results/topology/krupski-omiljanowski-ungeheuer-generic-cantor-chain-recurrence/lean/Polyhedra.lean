import Transfer
open scoped Topology BigOperators
open Set Metric Filter Function TopologicalSpace
namespace KOU
noncomputable section
universe u

/-- Zero-dimensional here means a topological basis of clopen sets, equivalent
    to covering dimension zero for compact metrizable spaces. -/
def ZeroDim (T : Type u) [TopologicalSpace T] : Prop :=
  IsTopologicalBasis {U : Set T | IsClopen U}

/-- Standard barycentric realization of a finite abstract simplicial complex.
    Finite vertex set, nonnegative barycentric coordinates summing to one,
    whose support is contained in a face. -/
def Realization (n : ℕ) (K : Set (Finset (Fin n))) : Set (Fin n→ℝ) :=
  {x | (∀ i, 0≤x i) ∧ (∑ i, x i)=1 ∧ ∃ s∈K, ∀ i∉s, x i=0}

def FinitePolyhedron (T : Type u) [TopologicalSpace T] : Prop :=
  ∃ (n : ℕ) (K : Set (Finset (Fin n))),
    (∀ s∈K, ∀ t : Finset (Fin n), t⊆s → t∈K) ∧ Nonempty (T ≃ₜ Realization n K)

def SmallPoly (T : Type u) [MetricSpace T] [CompactSpace T] : Prop :=
  ∀ δ>0, ∃ S : Set T, IsCompact S ∧ S.Nonempty ∧ PerfectSpace S ∧ FinitePolyhedron S ∧
    ∃ r : C(T,S), (∀ y : S, r y=y) ∧ ∀ x:T, dist (r x:T) x<δ

def PolyANRPrior : Prop :=
  ∀ (T : Type u) [MetricSpace T] [CompactSpace T], FinitePolyhedron T → ANR T

/-- KOU Theorems 2.5 and 3.3, which concern zero-dimensionality only;
    restated using the equivalent clopen-basis condition for compact metrizable CR. -/
def ZeroCRPrior : Prop :=
  ∀ (T : Type u) [MetricSpace T] [CompactSpace T] [Nonempty T],
    SmallPoly T → ∀ᶠ f : C(T,T) in residual C(T,T), ZeroDim (CR f)

/-- Classical Cantor characterization, applied to the compact metric subspace. -/
def CantorPrior : Prop :=
  ∀ (T : Type u) [MetricSpace T] [CompactSpace T] (K : Set T),
    K.Nonempty → Perfect K → ZeroDim K → Nonempty (K ≃ₜ (ℕ→Bool))

variable {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]

theorem poly_to_ANR (h : PolyANRPrior.{u}) (hp : SmallPoly X) : SmallANR X := by
  intro δ hδ
  obtain ⟨S,hS,hN,hP,hF,r,hFix,hSmall⟩ := hp δ hδ
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  exact ⟨S,hS,hN,hP,h S hF,r,hFix,hSmall⟩

theorem generic_Cantor (hNE : NonemptyCRPrior.{u}) (hClosed : ClosedCRPrior.{u})
    (hUSC : USCPrior.{u}) (hRetr : RetractCRPrior.{u}) (hExt : ANRExtensionPrior.{u})
    (hPoly : PolyANRPrior.{u}) (hZero : ZeroCRPrior.{u}) (hCantor : CantorPrior.{u})
    (hSmall : SmallPoly X) :
    ∀ᶠ f : C(X,X) in residual C(X,X), Nonempty (CR f ≃ₜ (ℕ→Bool)) := by
  filter_upwards [generic_perfect hNE hClosed hUSC hRetr hExt (poly_to_ANR hPoly hSmall),
    hZero X hSmall] with f hP hZ
  exact hCantor X (CR f) (hNE X f) hP hZ

/-- No vacuity: the mapping space is complete and hence Baire for the actual uniform metric. -/
theorem mapping_complete : CompleteSpace C(X,X) := inferInstance
theorem mapping_baire : BaireSpace C(X,X) := inferInstance

end
end KOU
