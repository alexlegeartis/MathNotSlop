module

public import TwistSpace
public import DifferentialGeometry.Geometry.Metric.Quotient
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric
public import DifferentialGeometry.Geometry.Metric.Scaling
public import DifferentialGeometry.Geometry.Metric.Euclidean
public import DifferentialGeometry.Geometry.Metric.WarpedProduct
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

noncomputable section
open Real Set Module Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff RealInnerProductSpace
namespace Katz.Twist
variable {m d : ℕ} (G : Model m d)

def angular : Ambient m d →L[ℝ] Ambient m d := LinearMap.toContinuousLinearMap
  { toFun := fun p ↦ WithLp.toLp 2 (WithLp.toLp 2 (fun j ↦ (G.R * G.θ j) • p.fst j), 0)
    map_add' := fun p q ↦ by apply ambient_ext <;> intro j <;> simp [smul_add]
    map_smul' := fun a p ↦ by apply ambient_ext <;> intro j <;> simp; ring }

def weight (p : S m d) := ‖angular G p.val‖^2
def warp (p : S m d) := (Real.sqrt (1 + weight G p))⁻¹

theorem denom (p : S m d) : 0 < 1 + weight G p := by unfold weight; positivity

theorem warp_pos (p : S m d) : 0 < warp G p := inv_pos.mpr (Real.sqrt_pos.mpr (denom G p))

theorem warp_sq (p : S m d) : warp G p ^ 2 = (1 + weight G p)⁻¹ := by
  rw [warp, inv_pow, Real.sq_sqrt (denom G p).le]

theorem rot_angular (k : ℤ) (p : Ambient m d) : angular G (rot G k p) = rot G k (angular G p) := by
  apply ambient_ext <;> intro j <;> simp [angular,rot,Complex.real_smul,mul_left_comm]

theorem warp_turn (k : ℤ) (p : S m d) : warp G (turn G k p) = warp G p := by
  unfold warp weight
  rw [show (turn G k p).val = rot G k p.val from rfl, rot_angular, LinearIsometry.norm_map]

variable [NeZero m]

theorem weight_smooth : ContMDiff (𝓡 (dim m d)) 𝓘(ℝ) ∞ (weight G) :=
  (angular G).contDiff.norm_sq (𝕜 := ℝ) |>.contMDiff.comp contMDiff_coe_sphere

theorem warp_smooth : ContMDiff (𝓡 (dim m d)) 𝓘(ℝ) ∞ (warp G) := by
  intro p
  apply ContMDiffAt.inv₀
  · exact (Real.contDiffAt_sqrt (denom G p).ne').contMDiffAt.comp p
      (contMDiffAt_const.add (weight_smooth G p))
  · exact (Real.sqrt_pos.mpr (denom G p)).ne'

def baseMetric := scaleMetric (G.R ^ 2) (sq_pos_of_pos G.pos)
  (roundMetric (n := dim m d) (E := Ambient m d))

def coverMetric : SmoothRiemannianMetric (model m d) (Cover m d) :=
  (baseMetric G).warpedProduct (euclideanMetric (E := ℝ)) (warp G) (warp_smooth G) (warp_pos G)

theorem proj_local : IsLocalDiffeomorph (model m d) (model m d) ∞ (proj G) :=
  MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul (n := ∞) (model m d)

theorem dIncl_turn (k : ℤ) (x : S m d) (v : TangentSpace (𝓡 (dim m d)) x) :
    dIncl (n := dim m d) (turn G k x)
      (mfderiv (𝓡 (dim m d)) (𝓡 (dim m d)) (turn G k) x v) =
    rot G k (dIncl (n := dim m d) x v) := by
  let i : S m d → Ambient m d := Subtype.val
  have hi : MDifferentiable (𝓡 (dim m d)) 𝓘(ℝ, Ambient m d) i :=
    (show ContMDiff (𝓡 (dim m d)) 𝓘(ℝ, Ambient m d) ∞ i from contMDiff_coe_sphere).mdifferentiable (by simp)
  have hr := ((rot G k).toContinuousLinearMap.contDiff (n := ∞)).contMDiff.mdifferentiable (by simp)
  have h := mvfderiv_comp_apply x (hi (turn G k x))
    ((turn_smooth G k).mdifferentiable (by simp) x) v
  have h' := mvfderiv_comp_apply x (hr (i x)) (hi x) v
  refine h.symm.trans (h'.trans ?_)
  change mfderiv 𝓘(ℝ, Ambient m d) 𝓘(ℝ, Ambient m d)
    (rot G k).toContinuousLinearMap (i x) _ = _
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

theorem cover_inner (x : Cover m d) (v w : TangentSpace (model m d) x) :
    (coverMetric G).inner x v w =
      G.R ^ 2 * ⟪dIncl (n := dim m d) x.1 v.1, dIncl (n := dim m d) x.1 w.1⟫ +
      warp G x.1 ^ 2 * (v.2 * w.2) := by
  erw [coverMetric, SmoothRiemannianMetric.warpedProduct_inner, baseMetric,
    scaleMetric_inner, roundMetric_inner, euclideanMetric_inner]
  change _ + _ * (⟪(v.2 : ℝ), (w.2 : ℝ)⟫) = _
  erw [Real.inner_apply]

theorem shift_mfderiv (k : Deck G) (x : Cover m d) (v : TangentSpace (model m d) x) :
    mfderiv (model m d) (model m d) (fun y : Cover m d ↦ k • y) x v =
      (mfderiv (𝓡 (dim m d)) (𝓡 (dim m d)) (turn G (power G k)) x.1 v.1, v.2) := by
  let l := fun s : ℝ ↦ s + (power G k : ℝ)
  have hl : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ l := (contDiff_id.add contDiff_const).contMDiff
  have h := mfderiv_prodMap (p := x)
    ((turn_smooth G (power G k)).mdifferentiable (by simp) x.1) (hl.mdifferentiable (by simp) x.2)
  change mfderiv _ _ (Prod.map (turn G (power G k)) l) x v = _
  rw [h, mfderiv_eq_fderiv]
  have h' : fderiv ℝ l x.2 = ContinuousLinearMap.id ℝ ℝ :=
    ((hasFDerivAt_id x.2).add_const (power G k : ℝ)).fderiv
  rw [h']
  rfl

open Geometry.Metric.Pullback.Diffeomorph

set_option maxHeartbeats 800000 in
theorem invariant (k : Deck G) :
    pullbackMetric (coverMetric G) (MulAction.smulDiffeomorph (n := ∞) (model m d) k) =
      coverMetric G := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [pullbackMetric_inner]
  change (coverMetric G).inner (k • x)
    (mfderiv (model m d) (model m d) (fun y : Cover m d ↦ k • y) x v)
    (mfderiv (model m d) (model m d) (fun y : Cover m d ↦ k • y) x w) = _
  erw [shift_mfderiv, shift_mfderiv, cover_inner, cover_inner]
  change G.R ^ 2 * ⟪dIncl (n := dim m d) (turn G (power G k) x.1) _,
    dIncl (n := dim m d) (turn G (power G k) x.1) _⟫ + warp G (turn G (power G k) x.1)^2 * _ = _
  erw [dIncl_turn, dIncl_turn, warp_turn, LinearIsometry.inner_map_map]

theorem descends :
    ∃! q : SmoothRiemannianMetric (model m d) (Space G),
      localPullMetric q (proj G) (proj_local G) = coverMetric G :=
  exists_unique_metric_of_surjective_localDiffeomorph _ _ _ Quotient.mk_surjective
    (metricFiberCompatible_quotientMk_of_invariant (coverMetric G) (invariant G))

def initial := (descends G).exists.choose

theorem initial_pull : localPullMetric (initial G) (proj G) (proj_local G) = coverMetric G :=
  (descends G).exists.choose_spec
end Katz.Twist
