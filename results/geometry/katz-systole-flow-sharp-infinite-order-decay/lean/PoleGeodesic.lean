module

public import Holonomy
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.Euclidean
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.PullbackLocalIso

@[expose] public section

noncomputable section
open Real Set Module Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff RealInnerProductSpace
namespace Katz.Twist
variable {m d : ℕ} (G : Model m d)

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality
open DifferentialGeometry.Geometry.Operator

def oneField : ContMDiffSection 𝓘(ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ) : ℝ → Type) where
  toFun _ := 1
  contMDiff_toFun := (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ)).mpr contDiff_const

theorem line_parallel (t : ℝ) :
    (leviCivitaConnection (euclideanMetric (E := ℝ))) oneField t 1 = 0 := by
  let g := euclideanMetric (E := ℝ)
  have he := covDerivAlong_euclideanMetric_eq_deriv (id : ℝ → ℝ) (fun _ ↦ (1 : ℝ)) t
  change covDerivAlong g id (fun s ↦ oneField (id s)) t = _ at he
  rw [← derivAlongWithin_leviCivita_eq_covDerivAlong _ _ _ (J := univ) (by simp)
      mdifferentiableAt_id BoundarylessManifold.isInteriorPoint,
    CovariantDerivative.derivAlongWithin_section _ mdifferentiableAt_id.mdifferentiableWithinAt
      (oneField.contMDiff.mdifferentiable (by simp) _),mfderivWithin_univ,mfderiv_id,
    deriv_const] at he
  exact he

variable [NeZero m]

def poleLoop : ℝ → Space G := proj G ∘ (meridian G).path

theorem meridian_infty : ContMDiff 𝓘(ℝ) (model m d) ∞ (meridian G).path :=
  contMDiff_const.prodMk contMDiff_id

theorem pole_periodic : Function.Periodic (poleLoop G) 1 := by
  intro t
  apply (proj_eq G _ _).mpr
  refine ⟨shift G 1, Prod.ext (turn_north G 1) ?_⟩
  change t + ((1 : ℤ) : ℝ) = t + 1
  simp

theorem pole_unit (t : ℝ) :
    let v := mfderiv 𝓘(ℝ) (model m d) (poleLoop G) t 1
    (initial G).inner (poleLoop G t) v v = 1 := by
  dsimp only [poleLoop]
  erw [mfderiv_comp_apply t ((proj_local G).mdifferentiable (by simp) _)
    ((meridian_infty G).mdifferentiable (by simp) t)]
  change (initial G).inner (proj G ((meridian G).path t))
    (dπ G _ ((meridian G).vel t)) (dπ G _ ((meridian G).vel t)) = _
  rw [← dπ_inner,meridian_vel]
  exact (vv G (north G,t)).trans (by simp [warp_north])

theorem meridian_parallel (t : ℝ) :
    covDerivAlong (coverMetric G) (meridian G).path (meridian G).vel t = 0 := by
  let Y := productVectorField (0 : SphereField m d) oneField
  have he : (meridian G).vel = fun s ↦ Y ((meridian G).path s) :=
    funext fun s ↦ meridian_vel G s
  have hs := (meridian_infty G).mdifferentiable (by simp) t
  have hf : mfderiv (𝓡 (dim m d)) 𝓘(ℝ) (warp G) (north G) = 0 := by
    ext v
    exact (meridian G).critical (meridian_length G) (s := 0) (by simp) v
  have hz := gradFun_eq_zero_of_mfderiv_eq_zero (baseMetric G) (warp G) hf
  rw [he,← derivAlongWithin_leviCivita_eq_covDerivAlong _ _ _ (J := univ) (by simp) hs
      BoundarylessManifold.isInteriorPoint,
    CovariantDerivative.derivAlongWithin_section _ hs.mdifferentiableWithinAt
      (Y.contMDiff.mdifferentiable (by simp) _),mfderivWithin_univ]
  change (leviCivitaConnection (coverMetric G)) Y (north G,t) ((meridian G).vel t) = 0
  rw [meridian_vel]
  unfold coverMetric Y ver
  erw [leviCivita_warpedProduct_vertical_vertical, hz, smul_zero, line_parallel]
  rfl

theorem pole_geodesic (t : ℝ) :
    Geodesic.Equation.HasGeodesicEquationAt (initial G) (poleLoop G) t := by
  apply hasGeodesicEquationAt_of_covDerivAlong_velocity_eq_zero_of_contMDiffAt_two
    _ _ _ (meridian_smooth G t)
  have he := covDerivAlong_velocity_map_of_local_isometry_on (coverMetric G) (initial G)
    isOpen_univ ((proj_local G).isLocalDiffeomorphOn (s := univ))
    (fun x _ ↦ dπ_inner G x) (meridian G).path (t := t) (mem_univ _) (meridian_infty G t)
  exact he.symm.trans ((congrArg (dπ G ((meridian G).path t)) (meridian_parallel G t)).trans
    (map_zero _))

end Katz.Twist
