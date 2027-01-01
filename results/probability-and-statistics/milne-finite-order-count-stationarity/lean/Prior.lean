import Process

namespace MFC
open scoped BigOperators ENNReal Matrix
open MeasureTheory Set Matrix
noncomputable section

/-- All conclusions of the standard Poisson random-measure construction for an
    arbitrary controlled Lebesgue density and finite weighted projection map.
    This package contains no stationarity conclusion and no special basis,
    determinant, cells, or code. Each field is a standard generic consequence
    of PRM existence, mapping, superposition, Campbell, Laplace functional,
    and first/second factorial moment measures. -/
structure ClusterResult {k m:ℕ} (d:(Fin k→ℝ)→ℝ)
    (mark:Fin k→Fin m) (w:Fin k→ℕ) (P:Process m) : Prop where
  actual : ∃ L:Measure (Measure (Fin k→ℝ)),TuplePoisson (intensity d) L ∧
    P=Measure.map (cluster mark w) L
  point : PointLaw P
  finite : FiniteIntensity P
  div : InfiniteDiv P
  simple : (∀ i,w i=1)→SimpleLaw P
  marginal : ∀ j i,mark i=j → (∀ l,mark l=j→l=i) → w i=1 →
    MarginalPoisson P j (Measure.map (fun x=>x i) (intensity d))
  generating : ∀ q A,(∀ r:Fin q,MeasurableSet (A r))→BoundedSets A→
    ∀ z:Fin m→Fin q→ℝ,OpenCube z →
    pgf P A z=Real.exp (exponent d (test mark w A z))

/-- Standard general Poisson cluster construction on the actual laws. 
    The finite-touch hypotheses are explicitly supplied. -/
def ClusterInput : Prop :=
  ∀ (k m:ℕ) (d:(Fin k→ℝ)→ℝ),Controlled d → SigmaFinite (intensity d) → intensity d ≪ volume →
    (∀ q (A:Fin q→Set ℝ),(∀ r,MeasurableSet (A r))→BoundedSets A→intensity d (touch A)≠∞) →
    ∀ (mark:Fin k→Fin m) (w:Fin k→ℕ),∃ P:Process m,ClusterResult d mark w P

/-- Standard finite-count PGF uniqueness, followed by monotone truncation for
    unbounded Borel sets. The shift is arbitrary, not tied to any construction. -/
def FddInput : Prop :=
  ∀ (m q:ℕ) (P Q:Process m),PointLaw P→PointLaw Q→∀ t:ℝ,
    (∀ A:Fin q→Set ℝ,(∀ r,MeasurableSet (A r))→BoundedSets A→
      ∀ z:Fin m→Fin q→ℝ,OpenCube z→pgf P A z=pgf Q (shifted A t) z) →
    ∀ A:Fin q→Set ℝ,(∀ r,MeasurableSet (A r))→jointLaw P A=jointLaw Q (shifted A t)

/-- Haar uniqueness on R: a nonzero, locally finite, translation-invariant
    pushforward of a controlled tuple intensity is a positive finite multiple
    of Lebesgue measure. Local finiteness follows from the supplied touch bound.
    This is only a generic measure-theoretic prior. -/
def HaarProjectionInput : Prop :=
  ∀ (k:ℕ) (d:(Fin k→ℝ)→ℝ),Controlled d →
    (∀ q (A:Fin q→Set ℝ),(∀ r,MeasurableSet (A r))→BoundedSets A→intensity d (touch A)≠∞) →
    (∀ x t,d (shift t x)=d x)→intensity d Set.univ≠0→
    ∀ i:Fin k,∃ c:ℝ≥0∞,c≠0 ∧ c≠∞ ∧
      Measure.map (fun x=>x i) (intensity d)=c • volume

/-- Simple on the marked space: multiplicity at each (time,mark) ≤1.
    Distinct marks may occur at the same time. -/
def MarkSimpleLaw {m:ℕ} (P:Process m) : Prop :=
  ∀ᵐ N ∂P, ∀ j x, N j {x}≤1

/-- Standard avoidance functional characterization of simple locally finite
    marked processes. A set of the marked space R×Fin m has exactly these
    mark slices. Equality of void probabilities gives equality of the
    finite count laws after translation. -/
def AvoidanceInput : Prop :=
  ∀ (m:ℕ) (P Q:Process m),PointLaw P→PointLaw Q→MarkSimpleLaw P→MarkSimpleLaw Q→∀ t:ℝ,
    (∀ A:Fin m→Set ℝ,(∀ r,MeasurableSet (A r))→BoundedSets A→
      voidLaw P A=voidLaw Q (shifted A t)) →
    ∀ (q:ℕ) (A:Fin q→Set ℝ),(∀ r,MeasurableSet (A r))→
      jointLaw P A=jointLaw Q (shifted A t)

/-- Product of one-mark law with n independent additional mark coordinates. -/
def appendLaw {n:ℕ} (P:Process 1) (R:Process n) : Process (n+1) :=
  Measure.map (fun X:Configuration 1 × Configuration n=>Fin.cons (X.1 0) X.2) (P.prod R)

/-- Existence of independent homogeneous Poisson appended marks (actual
    product of identically distributed positive-rate Poisson measure laws),
    and closure of point-law, finite intensity and infinite divisibility
    under independent products. No count-order conclusions are assumed. -/
def AppendInput : Prop :=
  ∀ n:ℕ,∃ R:Process n,PointLaw R ∧ FiniteIntensity R ∧ InfiniteDiv R ∧
    StrictStationary R ∧ HomogeneousMarginals R ∧
    (∃ L:Measure (Measure ℝ),IsProbabilityMeasure L ∧ R=Measure.pi (fun _:Fin n=>L)) ∧
    (∀ P:Process 1,PointLaw P→FiniteIntensity P→InfiniteDiv P→
      PointLaw (appendLaw P R) ∧ FiniteIntensity (appendLaw P R) ∧ InfiniteDiv (appendLaw P R))

end
end MFC
