module

public import TangentFrame
public import DifferentialGeometry.Geometry.Curvature.LocalPullbackRicci

@[expose] public section

noncomputable section
open Real Set Module Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff RealInnerProductSpace
namespace Katz.Twist
variable {m d : ℕ} (G : Model m d)

open DifferentialGeometry.Geometry.Curvature
variable [NeZero m]

def flipAt (a : ℝ) : ℝ ≃ₘ⟮𝓘(ℝ),𝓘(ℝ)⟯ ℝ where
  toFun t := 2*a - t
  invFun t := 2*a - t
  left_inv t := by simp
  right_inv t := by simp
  contMDiff_toFun := (contDiff_const.sub contDiff_id).contMDiff
  contMDiff_invFun := (contDiff_const.sub contDiff_id).contMDiff

def flip (m d : ℕ) [NeZero m] (a : ℝ) : Cover m d ≃ₘ⟮model m d,model m d⟯ Cover m d :=
  (Diffeomorph.refl (𝓡 (dim m d)) (S m d) ∞).prodCongr (flipAt a)

theorem flip_diff (a : ℝ) (x : Cover m d) (v : TV x) :
    mfderiv (model m d) (model m d) (flip m d a) x v = (v.1,-v.2) := by
  let f := fun t : ℝ ↦ 2*a - t
  have hd : MDifferentiable 𝓘(ℝ) 𝓘(ℝ) f := (flipAt a).contMDiff.mdifferentiable (by simp)
  have he := mfderiv_prodMap (p := x) (mdifferentiableAt_id (I := 𝓡 (dim m d))) (hd x.2)
  change mfderiv (model m d) (model m d) (Prod.map id f) x v = _
  rw [he,mfderiv_id,mfderiv_eq_fderiv]
  have h : fderiv ℝ f x.2 = -ContinuousLinearMap.id ℝ ℝ := by
    simpa [f,Pi.sub_def] using ((hasFDerivAt_const (𝕜 := ℝ) (2*a) x.2).sub (hasFDerivAt_id x.2)).fderiv
  rw [h]; rfl

theorem flip_isometry (a : ℝ) :
    localPullMetric (coverMetric G) (flip m d a) (flip m d a).isLocalDiffeomorph = coverMetric G := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  erw [localPullMetric_inner,flip_diff,flip_diff,cover_inner,cover_inner,neg_mul_neg]
  rfl

theorem mixed_zero (x : Cover m d) (v : SV x.1) :
    ricciTensor (coverMetric G) x (hor x v) (ver x) = 0 := by
  have h := ricciTensor_localPullMetric (coverMetric G) (flip m d x.2)
    (flip m d x.2).isLocalDiffeomorph x (hor x v) (ver x)
  rw [flip_isometry] at h
  let r (y : Cover m d) := ricciTensor (coverMetric G) y (v,0) (0,(-1 : ℝ))
  have hfix : flip m d x.2 x = x := Prod.ext rfl (by change 2*x.2 - x.2 = x.2; ring)
  erw [flip_diff,flip_diff] at h
  have h' : ricciTensor (coverMetric G) x (hor x v) (ver x) = r (flip m d x.2 x) := by
    refine h.trans ?_
    change ricciTensor (coverMetric G) (flip m d x.2 x) (v,-(0:ℝ)) (0,-1) = _
    rw [neg_zero]
  rw [hfix] at h'
  have hv : ((0,(-1 : ℝ)) : TV x) = -ver x := by
    change ((0,(-1 : ℝ)) : EuclideanSpace ℝ (Fin (dim m d)) × ℝ) = -((0,1) : EuclideanSpace ℝ (Fin (dim m d)) × ℝ)
    simp
  have hr : r x = -ricciTensor (coverMetric G) x (hor x v) (ver x) := by
    unfold r
    erw [hv,map_neg]
  linarith

theorem ric_split (x : Cover m d) (v : TV x) :
    ricciTensor (coverMetric G) x v v =
      ricciTensor (coverMetric G) x (hor x v.1) (hor x v.1) +
        v.2^2 * ricciTensor (coverMetric G) x (ver x) (ver x) := by
  let q := ricciTensor (coverMetric G) x
  have h : q (ver x) (hor x v.1) = 0 :=
    (ricciTensor_symm _ _ _ _).trans (mixed_zero G x v.1)
  have h' : q (hor x v.1) (ver x) = 0 := mixed_zero G x v.1
  refine (congrArg (fun w ↦ q w w) (split x v)).trans ?_
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h, h']
  unfold q
  ring
end Katz.Twist
