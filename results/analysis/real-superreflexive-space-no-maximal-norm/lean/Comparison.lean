import SpectralData
import GroupCore
import Mathlib.Analysis.Normed.Module.Bases

noncomputable section
namespace MaximalNorm

open scoped Quaternion

abbrev COp (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℂ Z] := Z →L[ℂ] Z

def FinRankK {𝕜 V : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] (T : V →L[𝕜] V) : Prop :=
  FiniteDimensional 𝕜 T.toLinearMap.range

/-- Literal strictly singular condition: no infinite-dimensional closed subspace
on which the operator is bounded below. -/
def StrictSingular {𝕜 V : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] (T : V →L[𝕜] V) : Prop :=
  ∀ U : Submodule 𝕜 V, IsClosed (U : Set V) → ¬FiniteDimensional 𝕜 U →
    ∀ c > (0:ℝ), ∃ x ∈ U, x ≠ 0 ∧ ‖T x‖ < c * ‖x‖

def NoUnconditional {𝕜 V : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] : Prop :=
  ∀ U : Submodule 𝕜 V, IsClosed (U : Set V) →
    IsEmpty (UnconditionalSchauderBasis ℕ 𝕜 U)

def Approximable {𝕜 V : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] : Set (V →L[𝕜] V) :=
  closure {T | FinRankK T}

variable {E Z B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B]

/-- Ferenczi (1997), Theorem 2: the real operator quotient embeds as one of
the real, complex or quaternion division algebras. The exact kernel is the
strictly singular ideal. -/
structure RealQuotient (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  q : Op E →ₐ[ℝ] ℍ
  continuous_q : Continuous q
  ker_eq : ∀ T, q T = 0 ↔ StrictSingular T

/-- The ordinary complexification of real operators and the ordinary quotient
by approximable operators, expressed by their defining map identities.
All spaces and algebra operations are actual Mathlib normed spaces/algebras. -/
structure ComparisonData (E Z B : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] where
  realQ : RealQuotient E
  cx : Op E →ₐ[ℝ] COp Z
  cx_norm : ∀ T, ‖cx T‖ = ‖T‖
  cx_SS : ∀ T, StrictSingular T → StrictSingular (cx T)
  pi : COp Z →ₐ[ℂ] B
  pi_contract : ∀ T, ‖pi T‖ ≤ ‖T‖
  pi_onto : Function.Surjective pi
  pi_ker : ∀ T, pi T = 0 ↔ T ∈ Approximable
  pi_norm : ∀ T, ‖pi T‖ = sInf {r : ℝ | ∃ A ∈ (Approximable : Set (COp Z)), r=‖T-A‖}

/-- Classical Fredholm alternative for a strictly singular perturbation of a
nonzero scalar identity. A two-sided parametrix exists modulo finite rank. -/
def SSParametrix (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℂ Z] : Prop :=
  ∀ T : COp Z, StrictSingular T → ∀ c : ℂ, c ≠ 0 →
    ∃ S : COp Z, FinRankK (S*(T-c•(1:COp Z))-1) ∧ FinRankK ((T-c•(1:COp Z))*S-1)

lemma comparison_unit (d : ComparisonData E Z B) (T : COp Z)
    (S : COp Z) (hl : FinRankK (S*T-1)) (hr : FinRankK (T*S-1)) :
    IsUnit (d.pi T) := by
  have hleft := (d.pi_ker (S*T-1)).2 (subset_closure hl)
  have hright := (d.pi_ker (T*S-1)).2 (subset_closure hr)
  rw [map_sub,map_mul,map_one,sub_eq_zero] at hleft hright
  exact ⟨⟨d.pi T,d.pi S,hright,hleft⟩,rfl⟩

lemma real_poly_SS (d : ComparisonData E Z B) (T : Op E)
    (hq : ‖d.realQ.q T‖=1) :
    StrictSingular (T*T - (2*(d.realQ.q T).re : ℝ) • T + 1) := by
  apply (d.realQ.ker_eq _).1
  rw [map_add,map_sub,map_mul,map_smul,map_one]
  exact quaternion_quadratic _ hq

lemma complex_poly_SS (d : ComparisonData E Z B) (T : Op E)
    (hq : ‖d.realQ.q T‖=1) :
    StrictSingular (algPoly (d.realQ.q T) (d.cx T)) := by
  have h := d.cx_SS _ (real_poly_SS d T hq)
  simpa only [map_add,map_sub,map_mul,map_smul,map_one,algPoly] using h

lemma poly_quotient_factor (d : ComparisonData E Z B) (T : Op E) (z : ℂ) :
    d.pi (algPoly (d.realQ.q T) (d.cx T) - scalarPoly (d.realQ.q T) z • (1:COp Z)) =
    (d.pi (d.cx T) - z • (1:B)) *
      (d.pi (d.cx T) + (z - (2*(d.realQ.q T).re:ℝ)) • (1:B)) := by
  rw [algPoly_factor,map_mul,map_sub,map_add,map_smul,map_smul,map_one]

lemma quotient_off_root (d : ComparisonData E Z B) (hFred : SSParametrix Z)
    (T : Op E) (hq : ‖d.realQ.q T‖=1) (z : ℂ)
    (hz : z ∉ ({rootPlus (d.realQ.q T),rootMinus (d.realQ.q T)} : Set ℂ)) :
    IsUnit (d.pi (d.cx T) - z • (1:B)) := by
  let q := d.realQ.q T
  have hp := complex_poly_SS d T hq
  obtain ⟨S,hl,hr⟩ := hFred _ hp _ (scalarPoly_ne q hq z hz)
  have hh := comparison_unit d _ S hl hr
  rw [poly_quotient_factor] at hh
  have hc : Commute (d.pi (d.cx T) - z • (1:B))
      (d.pi (d.cx T) + (z-(2*q.re:ℝ)) • (1:B)) := by
    apply Commute.sub_left
    · exact (Commute.refl _).add_right (by rw [Algebra.smul_def,mul_one]; exact (Algebra.commutes _ _).symm)
    · rw [Algebra.smul_def,mul_one]
      exact Algebra.commutes _ _
  exact (hc.isUnit_mul_iff.mp hh).1

lemma quotient_spectrum_two_roots (d : ComparisonData E Z B) (hFred : SSParametrix Z)
    (T : Op E) (hq : ‖d.realQ.q T‖=1) :
    spectrum ℂ (d.pi (d.cx T)) ⊆ {rootPlus (d.realQ.q T),rootMinus (d.realQ.q T)} := by
  intro z hz
  by_contra hn
  have hu := quotient_off_root d hFred T hq z hn
  rw [spectrum.mem_iff] at hz
  apply hz
  have hu' := hu.neg
  simpa [Algebra.smul_def,neg_sub] using hu'

/-- Standard spectral-radius consequence of bounded bilateral powers. -/
def SpectrumCircleLaw (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] : Prop :=
  ∀ u : (COp V)ˣ, (∃ K : ℝ, ∀ n : ℤ, ‖((u^n : (COp V)ˣ):COp V)‖ ≤ K) →
    spectrum ℂ (u:COp V) ⊆ Metric.sphere (0:ℂ) 1

/-- Atkinson's theorem (approximable operators are compact) and the standard
boundary approximate-eigenvector argument: a spectral boundary point whose
displacement is invertible modulo approximable operators is a finite-dimensional
eigenvalue. -/
def BoundaryFredholmLaw (d : ComparisonData E Z B) : Prop :=
  ∀ T : COp Z, ∀ z ∈ frontier (spectrum ℂ T),
    IsUnit (d.pi (T-z•(1:COp Z))) →
    (∃ x : Z, x ≠ 0 ∧ T x = z • x) ∧
      FiniteDimensional ℂ (T-z•(1:COp Z)).toLinearMap.ker

/-- FR 2013 Proposition 6.3, independently from the new comparison theorem:
a complex contraction with infinitely many unit-circle eigenvalues has an
unconditional basic sequence. -/
def FRSpectralLaw (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℂ Z] : Prop :=
  NoUnconditional (𝕜:=ℂ) (V:=Z) →
  ∀ T : COp Z, ‖T‖ ≤ 1 →
    {z : ℂ | ‖z‖=1 ∧ ∃ x : Z, x ≠ 0 ∧ T x=z•x}.Finite

lemma spectral_boundary_of_circle [CompleteSpace Z] (T : COp Z)
    (h : spectrum ℂ T ⊆ Metric.sphere (0:ℂ) 1) :
    spectrum ℂ T ⊆ frontier (spectrum ℂ T) := by
  have hi : interior (spectrum ℂ T) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro z hz
    have hh := interior_mono h hz
    rw [interior_sphere _ (by norm_num : (1:ℝ) ≠ 0)] at hh
    exact hh
  rw [(spectrum.isClosed T).frontier_eq,hi,Set.sdiff_empty]

lemma actual_spectrum_finite [CompleteSpace Z] (d : ComparisonData E Z B)
    (hFred : SSParametrix Z) (hbound : BoundaryFredholmLaw d)
    (hFR : FRSpectralLaw Z) (hNo : NoUnconditional (𝕜:=ℂ) (V:=Z))
    (T : Op E) (hq : ‖d.realQ.q T‖=1)
    (hcn : ‖d.cx T‖≤1) (hcircle : spectrum ℂ (d.cx T) ⊆ Metric.sphere (0:ℂ) 1) :
    (spectrum ℂ (d.cx T)).Finite := by
  let q := d.realQ.q T
  have hF := hFR hNo (d.cx T) hcn
  apply (hF.union ((Set.finite_singleton (rootMinus q)).insert (rootPlus q))).subset
  intro z hz
  by_cases hroot : z ∈ ({rootPlus q,rootMinus q} : Set ℂ)
  · exact Or.inr hroot
  · apply Or.inl
    have hu := quotient_off_root d hFred T hq z hroot
    rw [← map_one d.pi,← map_smul,← map_sub] at hu
    have he := (hbound _ z (spectral_boundary_of_circle _ hcircle hz) hu).1
    exact ⟨by simpa [Metric.mem_sphere,dist_eq_norm] using hcircle hz,he⟩

end MaximalNorm

