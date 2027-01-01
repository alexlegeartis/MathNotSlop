import Geometry
import Mathlib.Analysis.Calculus.ContDiff.Basic
open Set MeasureTheory Metric Filter
open scoped ENNReal Topology
namespace Baratchart
noncomputable section

/-- Precisely the two standard smooth compact hypersurfaces used below.
They have the usual regular level (sphere) and flat closed-ball charts
(disk); this predicate does not encode any approximation property. -/
def StandardSurface (n : ℕ) (C : Set (E n)) : Prop :=
  (∃ r:ℝ,0<r ∧ C=S n r) ∨ ∃ c r:ℝ,0<r ∧ C=disk n c r

/-- Classical surface-area facts for standard hypersurfaces: finite
positive (n−1)-Hausdorff measure, full support after normalization,
and finite Green energy when compactly contained in the ball.
The last property follows from the uniform O(t^(n−1)) small-ball
area estimate and the Newtonian/logarithmic energy layer-cake formula. -/
structure SurfacePrior (n : ℕ) : Prop where
  mass : ∀ C : Set (E n), StandardSurface n C →
    0 < (μH[((n-1:ℕ):ℝ)] : Measure (E n)) C ∧
    (μH[((n-1:ℕ):ℝ)] : Measure (E n)) C < ∞
  support : ∀ C : Set (E n), StandardSurface n C → (area n C).support=C
  energy_fin : ∀ C : Set (E n), StandardSurface n C → compactInside C → energy n (area n C)<∞

/-- General classical exterior uniqueness and fundamental-solution
representation, not an assumption about finite nodes or a source family.
For compact volume-null C with connected complement inside the unit
ball, equal boundary potentials of two carried probabilities imply equal
measures: exterior maximum principle for their difference, harmonic
unique continuation on Cᶜ, local integrability, distributional Laplacian. -/
structure PotentialPrior (n : ℕ) : Prop where
  exterior_cont : ∀ (μ : Measure (E n)) (C : Set (E n)),
    prob μ → compactInside C → carried μ C → ContinuousOn (pot n μ) Cᶜ
  exterior_integrable : ∀ (μ : Measure (E n)) (C : Set (E n)),
    prob μ → compactInside C → carried μ C → ∀ x∈Cᶜ,Integrable (fun y=>ker n (x-y)) μ
  /-- Exterior Dirichlet uniqueness for a difference of probability potentials. -/
  exterior_eq : ∀ (μ ν : Measure (E n)) (C : Set (E n)),
    prob μ → prob ν → compactInside C → carried μ C → carried ν C →
    (∀ x∈S n 1,pot n μ x=pot n ν x) →
    ∀ x : E n,1<‖x‖→pot n μ x=pot n ν x
  /-- Harmonic unique continuation on a connected complement. -/
  continue_eq : ∀ (μ ν : Measure (E n)) (C : Set (E n)),
    prob μ → prob ν → compactInside C → carried μ C → carried ν C →
    IsConnected Cᶜ →
    (∀ x : E n,1<‖x‖→pot n μ x=pot n ν x) →
    ∀ x∈Cᶜ,pot n μ x=pot n ν x
  /-- Injectivity of locally integrable fundamental potentials, via their
  distributional Laplacian. This holds without a support-nullity or
  a complement-connectivity assumption. -/
  ae_injective : ∀ (μ ν : Measure (E n)) (C : Set (E n)),
    prob μ → prob ν → compactInside C → carried μ C → carried ν C →
    (pot n μ =ᵐ[(volume : Measure (E n))] pot n ν) → μ=ν
  shell : ∀ r:ℝ,0<r → ∀ x : E n,r<‖x‖ → pot n (sigma n r) x=ker n x

/-- The composite exterior-data injectivity statement follows from the
three classical inputs and the actual null set. -/
lemma PotentialPrior.unique {n : ℕ} (v : PotentialPrior n)
    (μ ν : Measure (E n)) (C : Set (E n))
    (hμ : prob μ) (hν : prob ν) (hC : compactInside C)
    (hcμ : carried μ C) (hcν : carried ν C)
    (hnul : volume C=0) (hconn : IsConnected Cᶜ)
    (hb : ∀ x∈S n 1,pot n μ x=pot n ν x) : μ=ν := by
  apply v.ae_injective μ ν C hμ hν hC hcμ hcν
  have he := v.exterior_eq μ ν C hμ hν hC hcμ hcν hb
  have hco := v.continue_eq μ ν C hμ hν hC hcμ hcν hconn he
  have hmem : ∀ᵐ x ∂(volume : Measure (E n)), x∈Cᶜ := by
    rw [ae_iff]
    simpa using hnul
  exact hmem.mono hco

/-- The generic Green energy minimization theorem (compact set carrying
a finite-energy probability). Includes existence and finite energy, no
knowledge of its location within the support. -/
def EquilibriumPrior (n : ℕ) : Prop :=
  ∀ C : Set (E n), compactInside C →
    (∃ l : Measure (E n),admissible C l ∧ energy n l<∞) →
    ∃ l : Measure (E n),equilibrium C l ∧ energy n l<∞

/-- Generic classical Poisson representation and smoothness of the
Poisson kernel averaged against a finite measure with interior compact
support. Exact normalized sphere area and exact density formula. -/
structure PoissonPrior (n : ℕ) : Prop where
  mass : ∀ r:ℝ,0<r → ∀ y:E n,‖y‖<r →
    Integrable (poisson n r y) (sigma n r) ∧ (∫ z,poisson n r y z ∂sigma n r)=1
  represent : ∀ r:ℝ,0<r → ∀ y:E n,‖y‖<r → ∀ x:E n,r<‖x‖ →
    (∫ z,poisson n r y z * ker n (x-z) ∂sigma n r)=ker n (x-y)
  smooth : ∀ (r : ℝ) (μ : Measure (E n)) (C : Set (E n)),
    0<r → IsCompact C → C⊆ball 0 r → prob μ → carried μ C →
    ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (fun z=>∫ y,poisson n r y z ∂μ) Cᶜ

/-- A concrete sufficient witness for the source's surface assumptions:
an origin-centered sphere and a disjoint flat disk, each with a positive
density smooth on an open neighborhood. Standard smooth hypersurface
charts give the required manifold-with-boundary interpretation. -/
def SmoothSource (n : ℕ) (μ : Measure (E n)) (C : Set (E n)) : Prop :=
  prob μ ∧ μ.support=C ∧ compactInside C ∧
  ∃ (r c d : ℝ) (f g : E n→ℝ) (U V : Set (E n)),
    0<r ∧ 0<d ∧ C=S n r ∪ disk n c d ∧ Disjoint (S n r) (disk n c d) ∧
    IsOpen U ∧ S n r⊆U ∧ ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) f U ∧ (∀ x∈S n r,0<f x) ∧
    IsOpen V ∧ disk n c d⊆V ∧ ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) g V ∧ (∀ x∈disk n c d,0<g x) ∧
    μ=(sigma n r).withDensity (fun x=>ENNReal.ofReal (f x))+
       (area n (disk n c d)).withDensity (fun x=>ENNReal.ofReal (g x))

end
end Baratchart
