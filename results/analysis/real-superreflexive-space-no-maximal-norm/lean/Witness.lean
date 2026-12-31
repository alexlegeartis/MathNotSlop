import Approximation

noncomputable section
namespace MaximalNorm

universe u

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Uniform convexity of an equivalent norm, in the closed-unit-ball form.
Existence of such a norm is the standard equivalent characterization of
super-reflexivity. -/
def UniformConvexNorm (p : EqNorm V) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ x y : V,
    p.val x ≤ 1 → p.val y ≤ 1 → ε ≤ p.val (x-y) →
      p.val ((1/2:ℝ) • (x+y)) ≤ 1-δ

def SuperReflexive (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop :=
  ∃ p : EqNorm V, UniformConvexNorm p

/-- The precise earlier witness of FR Lemma 7.4 in arXiv v1 (Lemma 7.3
in the Duke version), with its realification properties stated immediately
before Problem 8.12. The witness is a closed subspace of a uniformly convex
complex HI space and fails the complex approximation property by
Szankowski's theorem. Nothing here assumes the new maximal-norm result. -/
structure FRWitness where
  Y : Type u
  [addY : NormedAddCommGroup Y]
  [spaceY : NormedSpace ℂ Y]
  [completeY : CompleteSpace Y]
  sep : TopologicalSpace.SeparableSpace Y
  reflexiveReal : Reflexive Y
  hiReal : HI Y
  infDimReal : ¬FiniteDimensional ℝ Y
  noUncReal : NoUnconditional (𝕜:=ℝ) (V:=Y)
  uniformlyConvex : UniformConvexNorm (referenceNorm : EqNorm Y)
  noAPcomplex : ¬ApproximationProperty ℂ Y
attribute [instance] FRWitness.addY FRWitness.spaceY FRWitness.completeY

/-- A space with a Schauder basis has the approximation property (the bounded
partial sum projections converge uniformly on compact sets). -/
def BasisAPLaw (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop :=
  Nonempty (SchauderBasis ℝ V) → ApproximationProperty ℝ V

lemma FRWitness.noAPreal (w : FRWitness.{u}) : ¬ApproximationProperty ℝ w.Y :=
  fun h => w.noAPcomplex (real_AP_implies_complex_AP h)

lemma FRWitness.noBasisReal (w : FRWitness.{u}) (hBasisAP : BasisAPLaw w.Y) : NoBasis w.Y :=
  ⟨fun b => w.noAPreal (hBasisAP ⟨b⟩)⟩

lemma FRWitness.hyp (w : FRWitness.{u}) (hBasisAP : BasisAPLaw w.Y) : RealHyp w.Y :=
  ⟨w.sep,w.reflexiveReal,w.hiReal,w.noBasisReal hBasisAP,w.infDimReal,w.noUncReal⟩

/-- Exactly the original two existence clauses, with the stronger asserted
compactness of every equivalent-norm isometry group included. -/
structure Counterexample where
  X : Type u
  [addX : NormedAddCommGroup X]
  [spaceX : NormedSpace ℝ X]
  [completeX : CompleteSpace X]
  sep : TopologicalSpace.SeparableSpace X
  superReflexive : SuperReflexive X
  compactAll : ∀ p : EqNorm X, IsCompact (Isometries p)
  noMaximal : ¬∃ p : EqNorm X, IsMaximal p
  noAT : ¬∃ p : EqNorm X, IsAlmostTransitive p
attribute [instance] Counterexample.addX Counterexample.spaceX Counterexample.completeX

theorem ferenczi_rosendal_problem_8_12 (laws : StandardLaws.{u})
    (witness : Nonempty FRWitness.{u})
    (hBasisAP : ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V],
      BasisAPLaw V)
    (hRenorm : ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V],
      RenormLaw V) :
    Nonempty Counterexample.{u} := by
  obtain ⟨w⟩ := witness
  have hh := w.hyp (hBasisAP w.Y)
  obtain ⟨hMax,hAT⟩ := no_equivalent_maximal_or_AT laws (hRenorm w.Y) hh
  exact ⟨{
    X := w.Y
    sep := w.sep
    superReflexive := ⟨referenceNorm,w.uniformlyConvex⟩
    compactAll := all_equiv_groups_compact laws (hRenorm w.Y) hh
    noMaximal := hMax
    noAT := hAT
  }⟩

end MaximalNorm

