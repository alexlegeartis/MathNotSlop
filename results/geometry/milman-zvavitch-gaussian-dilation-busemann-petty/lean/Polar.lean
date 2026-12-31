import GeometryBase
import RadialIntegral

namespace MZ
open Real MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology InnerProductSpace Pointwise
noncomputable section

def ambientMass {n:ℕ} (f:ℝ→ℝ) (K:Set (Vec n)) : ℝ :=
  ∫ x in K, f ‖x‖

/-- This is ordinary Lebesgue measure in the Euclidean subspace Hyper u,
using its own orthonormal-basis normalized volume, NOT ambient volume. -/
def sectionMass {n:ℕ} (u:Sphere n) (f:ℝ→ℝ) (K:Set (Vec n)) : ℝ :=
  ∫ x : Hyper u in {y : Hyper u | (y:Vec n)∈K}, f ‖x‖

def angular {n:ℕ} (σ:Measure (Sphere n)) (k:ℕ) (f:ℝ→ℝ) (ρ:Radius n) (r:ℝ) : ℝ :=
  ∫ v,primitive k f (r*ρ v) ∂σ

def equatorial {n:ℕ} {u:Sphere n} (τ:Measure (Equator u)) (k:ℕ)
    (f:ℝ→ℝ) (ρ:Radius n) (r:ℝ) : ℝ :=
  ∫ v,primitive k f (r*ρ (eqIncl v)) ∂τ

/-- Classical polar integration and one-coordinate spherical densities
on the actual Euclidean sphere and its actual central equators.
The two positive constants are the appropriate surface areas (with
factor 2 for absolute latitude). The coordinate formulas are stated for
continuous g supported in [0,1] and extended by zero to the full real
line, so the scalar measure is ordinary dz. No special signed witness
nor comparison assertion is included in this classical input. -/
structure PolarData (N:ℕ) where
  σ : Measure (Sphere (N+4))
  τ : ∀ u:Sphere (N+4), Measure (Equator u)
  σfinite : IsFiniteMeasure σ
  τfinite : ∀ u,IsFiniteMeasure (τ u)
  amb : ∀ (ρ:Radius (N+4)), Continuous ρ → (∀ v,0≤ρ v) →
    ∀ (f:ℝ→ℝ), Continuous f → ∀ r≥0,
      ambientMass f (radialSet ρ r)=angular σ (N+3) f ρ r
  sec : ∀ u (ρ:Radius (N+4)), Continuous ρ → (∀ v,0≤ρ v) →
    ∀ (f:ℝ→ℝ), Continuous f → ∀ r≥0,
      sectionMass u f (radialSet ρ r)=equatorial (τ u) (N+2) f ρ r
  cAmb : ℝ
  cEq : ℝ
  cAmb_pos : 0<cAmb
  cEq_pos : 0<cEq
  lat_ambient : ∀ (a:Sphere (N+4)) (g:ℝ→ℝ), Continuous g →
    (∀ z,z≤0∨1≤z→g z=0) →
      (∫ v,g (latitude a v) ∂σ)=cAmb*(∫ z,g z*sphereWeight N z)
  lat_equator : ∀ (a u:Sphere (N+4)) (g:ℝ→ℝ), Continuous g →
    (∀ z,z≤0∨1≤z→g z=0) →
    ∀ s:ℝ, s=1-latitude a u^2 → 0<s →
      (∫ v,g (latitude a (eqIncl v)) ∂τ u)=
        (cEq/(Real.sqrt s)^(N+1))*(∫ z,g z*ker N s (z^2))

theorem sphere_integ {n:ℕ} {σ:Measure (Sphere n)} [IsFiniteMeasure σ]
    {f:Sphere n→ℝ} (hf:Continuous f) : Integrable f σ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem eq_integ {n:ℕ} {u:Sphere n} {τ:Measure (Equator u)} [IsFiniteMeasure τ]
    {f:Equator u→ℝ} (hf:Continuous f) : Integrable f τ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem ang_integ {n k:ℕ} {σ:Measure (Sphere n)} [IsFiniteMeasure σ] {f:ℝ→ℝ}
    (hf:Continuous f) {ρ:Radius n} (hρ:Continuous ρ) (r:ℝ) :
    Integrable (fun v=>primitive k f (r*ρ v)) σ :=
  sphere_integ ((primitive_cont hf).comp (continuous_const.mul hρ))

theorem equ_integ {n k:ℕ} {u:Sphere n} {τ:Measure (Equator u)} [IsFiniteMeasure τ] {f:ℝ→ℝ}
    (hf:Continuous f) {ρ:Radius n} (hρ:Continuous ρ) (r:ℝ) :
    Integrable (fun v=>primitive k f (r*ρ (eqIncl v))) τ :=
  eq_integ ((primitive_cont hf).comp (continuous_const.mul (hρ.comp (eqIncl_cont u))))

/-- Actual intersection with the closed Euclidean ball is the radial
pointwise minimum; valid including cutoff 0. -/
theorem radial_trunc {n:ℕ} (ρ:Radius n) (r R:ℝ) :
    radialSet ρ r ∩ Metric.closedBall (0:Vec n) R =
      radialSet (fun v=>min R (r*ρ v)) 1 := by
  ext x
  constructor
  · rintro ⟨⟨v,t,ht0,ht,rfl⟩,hx⟩
    have hh:t≤R:=by
      simpa [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht0,norm_sphere] using hx
    exact ⟨v,t,ht0,by rw [one_mul]; exact le_min hh ht,rfl⟩
  · rintro ⟨v,t,ht0,ht,rfl⟩
    rw [one_mul] at ht
    refine ⟨⟨v,t,ht0,ht.trans (min_le_right ..),rfl⟩,?_⟩
    have hh:=ht.trans (min_le_left ..)
    simpa [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht0,norm_sphere]

end
end MZ
