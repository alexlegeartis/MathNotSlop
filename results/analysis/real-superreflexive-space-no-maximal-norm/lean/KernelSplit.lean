import CyclicCompact

noncomputable section
namespace MaximalNorm

open Topology Set

variable {E Z B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B]

/-- The actual strong operator topology restricted to the reference-norm
isometry group, given by pointwise convergence on E. -/
def strongTopology (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    TopologicalSpace (G E) :=
  TopologicalSpace.induced (fun g : G E => fun x : E => isoVal referenceNorm g x) inferInstance

def StrongClosed (N : Subgroup (G E)) : Prop :=
  @IsClosed (G E) (strongTopology E) (N : Set (G E))

/-- The standard automatic-continuity consequence of the Polish SOT isometry
group, Borel norm balls and norm-separability (the proof of FR Proposition
3.5 uses this Borel homomorphism theorem). -/
def AutomaticContinuityLaw (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  TopologicalSpace.IsSeparable (Isometries (referenceNorm : EqNorm E)) →
    @Continuous (G E) (G E) (strongTopology E) inferInstance id

def HI (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  (∀ P : Op E, Idempotent P → FiniteDimensional ℝ P.toLinearMap.range ∨ FiniteDimensional ℝ P.toLinearMap.ker) ∧
  ∀ U : Submodule ℝ E, IsClosed (U : Set E) →
    ∀ P : Op U, Idempotent P →
    FiniteDimensional ℝ P.toLinearMap.range ∨ FiniteDimensional ℝ P.toLinearMap.ker

def NoBasis (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  IsEmpty (SchauderBasis ℝ E)

def Reflexive (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ f : (E →L[ℝ] ℝ) →L[ℝ] ℝ, ∃ x : E, ∀ φ : E →L[ℝ] ℝ, f φ = φ x

/-- Adding a finite-dimensional complementary space to a Schauder basis
preserves existence of a Schauder basis (classical). -/
def FiniteExtensionBasisLaw (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ P : Op E, Idempotent P → FiniteDimensional ℝ P.toLinearMap.ker →
    Nonempty (SchauderBasis ℝ P.toLinearMap.range) → Nonempty (SchauderBasis ℝ E)

lemma no_complement_basis (hHI : HI E) (hNo : NoBasis E) (hAdd : FiniteExtensionBasisLaw E)
    (P : Op E) (hP : Idempotent P) (hInf : ¬FiniteDimensional ℝ P.toLinearMap.range) :
    IsEmpty (SchauderBasis ℝ P.toLinearMap.range) := by
  refine ⟨fun b => ?_⟩
  have hK : FiniteDimensional ℝ P.toLinearMap.ker :=
    (hHI.1 P hP).resolve_left hInf
  obtain ⟨b'⟩ := hAdd P hP hK ⟨b⟩
  exact hNo.false b'

/-- The canonical finite-dimensional displacement and fixed-space splitting
from FR Lemma 3.7, with the bounded coordinate maps written explicitly. -/
structure CanonicalSplit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : Subgroup (G E)) where
  F : Submodule ℝ E
  H : Submodule ℝ E
  finF : FiniteDimensional ℝ F
  closedF : IsClosed (F : Set E)
  closedH : IsClosed (H : Set E)
  pF : E →L[ℝ] F
  pH : E →L[ℝ] H
  sum : ∀ x : E, (pF x : E) + (pH x : E) = x
  FF : ∀ x : F, pF x = x
  HH : ∀ x : H, pH x = x
  FH : ∀ x : H, pF x = 0
  HF : ∀ x : F, pH x = 0
  fixed : ∀ x : E, x ∈ H ↔ ∀ n : G E, n ∈ N → isoVal referenceNorm n x = x
  displacements : F = Submodule.span ℝ {y : E | ∃ n : G E, n ∈ N ∧ ∃ x : E,
      y = isoVal referenceNorm n x - x}

/-- FR Corollary 4.15 (including the infinite-dimensional alternative in its
proof) and Lemma 3.7. Strongly closed is relative to the isometry group,
which is SOT closed in invertible operators. -/
def FRDecompositionLaw (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ N : Subgroup (G E), StrongClosed N →
    (∀ n ∈ N, FinRank (isoVal referenceNorm n - 1)) →
    Nonempty (CanonicalSplit N) ∨ ∃ P : Op E, Idempotent P ∧
      ¬FiniteDimensional ℝ P.toLinearMap.range ∧ Nonempty (SchauderBasis ℝ P.toLinearMap.range)

def kernelN (d : ComparisonData E Z B) : Subgroup (G E) := (quaternionRep d).ker

lemma kernelN_eq (d : ComparisonData E Z B) (u : G E) :
    u ∈ kernelN d ↔ realVal d u=1 := by
  constructor
  · intro h
    change quaternionRep d u = 1 at h
    exact congrArg quatVal h
  · intro h
    change quaternionRep d u = 1
    apply quatVal_injective
    exact h

lemma kernelN_strong_closed (d : ComparisonData E Z B)
    (hAuto : AutomaticContinuityLaw E)
    (hSep : TopologicalSpace.IsSeparable (Isometries (referenceNorm : EqNorm E))) :
    StrongClosed (kernelN d) := by
  have hc : @Continuous (G E) UQuat (strongTopology E) inferInstance (quaternionRep d) :=
    @Continuous.comp (G E) (G E) UQuat (strongTopology E) inferInstance inferInstance id _
      (quaternionRep_continuous d) (hAuto hSep)
  change @IsClosed _ (strongTopology E) ((quaternionRep d) ⁻¹' {1})
  exact @IsClosed.preimage (G E) UQuat (strongTopology E) inferInstance (quaternionRep d) hc {1} isClosed_singleton

lemma canonical_kernel_split (d : ComparisonData E Z B)
    (hAuto : AutomaticContinuityLaw E) (hSep : TopologicalSpace.IsSeparable (Isometries (referenceNorm : EqNorm E)))
    (hFin : FRFinitaryLaw E) (hUnc : NoUnconditional (𝕜:=ℝ) (V:=E))
    (hSplit : FRDecompositionLaw E) (hHI : HI E) (hNo : NoBasis E)
    (hAdd : FiniteExtensionBasisLaw E) : Nonempty (CanonicalSplit (kernelN d)) := by
  rcases hSplit _ (kernelN_strong_closed d hAuto hSep)
    (fun n hn => kernel_finite_rank d hFin hUnc n ((kernelN_eq d n).1 hn)) with h|⟨P,hP,hInf,hBasis⟩
  · exact h
  · obtain ⟨b⟩ := hBasis
    exact False.elim ((no_complement_basis hHI hNo hAdd P hP hInf).false b)

lemma kernel_conj_mem (d : ComparisonData E Z B) (g n : G E) (hn : n ∈ kernelN d) :
    g*n*g⁻¹ ∈ kernelN d := by
  change quaternionRep d (g*n*g⁻¹) = 1
  change quaternionRep d n = 1 at hn
  rw [map_mul,map_mul,map_inv,hn,mul_one,mul_inv_cancel]

lemma iso_action_mul (g h : G E) (x : E) :
    isoVal referenceNorm (g*h) x = isoVal referenceNorm g (isoVal referenceNorm h x) := by
  rw [map_mul]
  rfl

lemma kernel_H_invariant (d : ComparisonData E Z B) (s : CanonicalSplit (kernelN d))
    (g : G E) (x : E) (hx : x ∈ s.H) : isoVal referenceNorm g x ∈ s.H := by
  apply (s.fixed _).2
  intro n hn
  have h := (s.fixed x).1 hx (g⁻¹*n*g⁻¹⁻¹)
    (kernel_conj_mem d g⁻¹ n hn)
  have he : g*(g⁻¹*n*g⁻¹⁻¹)=n*g := by group
  calc
    isoVal referenceNorm n (isoVal referenceNorm g x) =
        isoVal referenceNorm (n*g) x := (iso_action_mul n g x).symm
    _ = isoVal referenceNorm (g*(g⁻¹*n*g⁻¹⁻¹)) x := by rw [he]
    _ = _ := by rw [iso_action_mul,h]

lemma kernel_F_invariant (d : ComparisonData E Z B) (s : CanonicalSplit (kernelN d))
    (g : G E) (x : E) (hx : x ∈ s.F) : isoVal referenceNorm g x ∈ s.F := by
  have hs : s.F ≤ s.F.comap (isoVal referenceNorm g).toLinearMap := by
    rw [s.displacements]
    apply Submodule.span_le.2
    rintro y ⟨n,hn,z,rfl⟩
    change isoVal referenceNorm g (isoVal referenceNorm n z-z) ∈ Submodule.span ℝ
      {y : E | ∃ n : G E, n ∈ kernelN d ∧ ∃ x : E, y = isoVal referenceNorm n x - x}
    rw [map_sub]
    apply Submodule.subset_span
    refine ⟨g*n*g⁻¹,kernel_conj_mem d g n hn,isoVal referenceNorm g z,?_⟩
    rw [← iso_action_mul,← iso_action_mul]
    congr 1
    group
  exact hs hx

end MaximalNorm

