module

public import Rigidity
public import DifferentialGeometry.Geometry.Connection.WarpedProduct
public import DifferentialGeometry.Geometry.Connection.LeviCivita.AlongCurve
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.PullbackLocalIsoDifferentiable
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.LinearEquiv

@[expose] public section

noncomputable section
open Real Set Module Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff RealInnerProductSpace
namespace Katz.Twist
variable {m d : ℕ} (G : Model m d)

open Bundle DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction

variable [NeZero m]
abbrev dπ (x : Cover m d) := mfderiv (model m d) (model m d) (proj G) x

theorem dπ_inner (x : Cover m d) (v w : TV x) :
    (coverMetric G).inner x v w = (initial G).inner (proj G x) (dπ G x v) (dπ G x w) := by
  rw [← initial_pull,localPullMetric_inner]

set_option synthInstance.maxHeartbeats 130000 in
set_option maxHeartbeats 800000 in
theorem dπ_shift (k : Deck G) (x : Cover m d) (v : TV x) :
    dπ G (k • x) (mfderiv (model m d) (model m d) (fun y : Cover m d ↦ k • y) x v) =
      dπ G x v := by
  have he : proj G ∘ (fun y : Cover m d ↦ k • y) = proj G :=
    funext fun y ↦ (proj_eq G _ _).mpr ⟨k,rfl⟩
  have hs : ContMDiff (model m d) (model m d) ∞ (fun y : Cover m d ↦ k • y) :=
    (MulAction.smulDiffeomorph (n := ∞) (model m d) k).contMDiff
  have h := mfderiv_comp_apply x ((proj_local G).mdifferentiable (by simp) (k • x))
    (hs.mdifferentiable (by simp) x) v
  rw [he] at h
  exact h.symm

abbrev SphereField (m d : ℕ) [NeZero m] := ContMDiffSection (𝓡 (dim m d))
  (EuclideanSpace ℝ (Fin (dim m d))) ∞ (TangentSpace (𝓡 (dim m d)) : S m d → Type)

def across (Y : SphereField m d) := productVectorField Y
  (0 : ContMDiffSection 𝓘(ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ) : ℝ → Type))

variable {G}

theorem Up.horizontal_cov (p : Up G) (hp : p.length (initial G) = 1) (Y : SphereField m d)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (leviCivitaConnection (coverMetric G)) (across Y) (p.path t) (p.vel t) = 0 := by
  have hz : (p.vel t).1 = 0 := ((p.rigidity hp).2 t ht).2.1
  have hd := p.critical hp ht (Y (p.path t).1)
  unfold across coverMetric
  erw [leviCivita_warpedProduct_productVectorField,hz,hd]
  simp only [ContMDiffSection.coe_zero, CovariantDerivative.zero, Pi.zero_apply,
    map_zero, mul_zero, zero_smul, zero_div, smul_zero, add_zero, sub_zero]
  erw [map_zero ((leviCivitaConnection (baseMetric G)) Y (p.path t).1)]
  refine Prod.ext ?_ ?_
  · rfl
  change (0 : ℝ) + 0 = 0
  norm_num

theorem Up.horizontal_parallel (p : Up G) (hp : p.length (initial G) = 1) (Y : SphereField m d)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    covDerivAlong (coverMetric G) p.path (fun s ↦ across Y (p.path s)) t = 0 := by
  have hs := p.smooth.mdifferentiable (by simp) t
  rw [← derivAlongWithin_leviCivita_eq_covDerivAlong _ _ _ (J := univ) (by simp) hs
      BoundarylessManifold.isInteriorPoint,
    CovariantDerivative.derivAlongWithin_section _ hs.mdifferentiableWithinAt
      ((across Y).contMDiff.mdifferentiable (by simp) _), mfderivWithin_univ]
  exact p.horizontal_cov hp Y ht

def Up.field (p : Up G) (Y : SphereField m d) (s : ℝ) :=
  dπ G (p.path s) (across Y (p.path s))

theorem Up.field_diff (p : Up G) (Y : SphereField m d) (s : ℝ) :
    DifferentiableAt ℝ (chartRepAt (I := model m d) (proj G ∘ p.path) (p.field Y) s) s := by
  refine ((mdifferentiableAt_tangentField_iff (I := model m d)).mp ?_).2
  have h := ((proj_local G).contMDiff.contMDiff_tangentMap (m := 1) (by simp)).comp
    (((across Y).contMDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp p.smooth)
  exact h.mdifferentiable (by simp) s

theorem Up.field_parallel (p : Up G) (hp : p.length (initial G) = 1) (Y : SphereField m d)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    covDerivAlong (initial G) (proj G ∘ p.path) (p.field Y) t = 0 := by
  have hs := p.smooth.mdifferentiable (by simp) t
  have hv := ((across Y).contMDiff.mdifferentiable (by simp) _).comp t hs
  have hd : DifferentiableAt ℝ
      (chartRepAt (I := model m d) p.path (fun s ↦ across Y (p.path s)) t) t :=
    (mdifferentiableAt_tangentField_iff.mp hv).2
  have h := covDerivAlong_map_localIso_of_mdifferentiableAt (coverMetric G) (initial G)
    (proj_local G) (dπ_inner G) p.path (fun s ↦ across Y (p.path s)) t hs hd
  rw [p.horizontal_parallel hp Y ht,map_zero] at h
  exact h.symm

theorem Up.transport (p : Up G) (hp : p.length (initial G) = 1) (Y : SphereField m d)
    (hc : ContMDiff 𝓘(ℝ) (model m d) (2 : ℕ∞) (proj G ∘ p.path)) :
    parallelTransportLinearEquivOnIcc (initial G) (proj G ∘ p.path) hc zero_lt_one
      (p.field Y 0) = p.field Y 1 := by
  rw [parallelTransportLinearEquivOnIcc_apply]
  refine parallel_transport_unique_of_eq_at_point (initial G) (proj G ∘ p.path)
    le_rfl hc (lo := 0) (hi := 1) _ (p.field Y) ?_ (fun t _ ↦ p.field_diff Y t)
    ?_ (p.field_parallel hp Y) (t₀ := 0) (by simp) ?_ 1 (by simp)
  · intro t ht; exact parallelTransportSectionOnIcc_differentiableAt _ _ _ _ _ ht
  · intro t ht; exact parallelTransportSectionOnIcc_covDerivAlong _ _ _ _ _ ht
  · exact parallelTransportSectionOnIcc_initial _ _ _ _ _

end Katz.Twist
