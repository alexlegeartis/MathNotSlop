module

public import TwistLoops
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.Shape
public import DifferentialGeometry.Geometry.Operator.HessianComposition
public import DifferentialGeometry.Geometry.Bundle.PartialMfderiv.Basic
public import DifferentialGeometry.Geometry.Curvature.WarpedProduct.RealFiber

@[expose] public section

noncomputable section
open Real Set Module Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff RealInnerProductSpace
namespace Katz.Twist
variable {m d : ℕ} (G : Model m d)

open Bundle DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
variable [NeZero m]
abbrev V (x : S m d) := TangentSpace (𝓡 (dim m d)) x
abbrev D (x : S m d) := dIncl (n := dim m d) x
abbrev A (p : S m d) := angular G p.val
abbrev b (x : S m d) (v : V x) := ⟪A G x, angular G (D x v)⟫

theorem A_diff : MDifferentiable (𝓡 (dim m d)) 𝓘(ℝ,Ambient m d) (A G) :=
  (((angular G).contDiff (n := ∞)).contMDiff.comp contMDiff_coe_sphere).mdifferentiable (by simp)

theorem angular_deriv {F : S m d → Ambient m d} {x : S m d}
    (h : MDifferentiableAt (𝓡 (dim m d)) 𝓘(ℝ,Ambient m d) F x) (v : V x) :
    mfderiv (𝓡 (dim m d)) 𝓘(ℝ,Ambient m d) ((angular G) ∘ F) x v =
      angular G (mvfderiv (𝓡 (dim m d)) F x v) := by
  rw [mfderiv_comp x (((angular G).contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) _) h,
    mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

theorem A_deriv (x : S m d) (v : V x) :
    mfderiv (𝓡 (dim m d)) 𝓘(ℝ,Ambient m d) (A G) x v = angular G (D x v) :=
  angular_deriv G ((show ContMDiff (𝓡 (dim m d)) 𝓘(ℝ,Ambient m d) ∞
      (fun p : S m d ↦ p.val) from contMDiff_coe_sphere).mdifferentiable (by simp) x) v

theorem weight_deriv (x : S m d) (v : V x) :
    mvfderiv (𝓡 (dim m d)) (weight G) x v = 2 * b G x v := by
  have hw : weight G = fun p ↦ ⟪A G p, A G p⟫ := funext fun _ ↦ (real_inner_self_eq_norm_sq _).symm
  rw [hw]
  refine (Geometry.mfderiv_inner (n := dim m d) (A_diff G x) (A_diff G x) v).trans ?_
  erw [A_deriv,two_mul]
  change ⟪angular G (D x v), A G x⟫ + b G x v = _
  exact congrArg (· + b G x v) (real_inner_comm (A G x) (angular G (D x v)))

theorem warp_deriv (x : S m d) (v : V x) :
    mvfderiv (𝓡 (dim m d)) (warp G) x v = -(warp G x ^ 3) * b G x v := by
  have h := (Real.sqrt_pos.mpr (denom G x)).ne'
  let φ := fun u : ℝ ↦ (Real.sqrt (1 + u))⁻¹
  have hd : HasDerivAt φ (-(warp G x ^ 3)/2) (weight G x) := by
    convert (((hasDerivAt_id' (weight G x)).const_add (1 : ℝ)).sqrt
      (denom G x).ne').inv h using 1
    unfold warp
    field_simp
  have he := mvfderiv_comp_eq_deriv_mul x hd.differentiableAt
    ((weight_smooth G).mdifferentiable (by simp) x) v
  rw [hd.deriv, weight_deriv] at he
  exact he.trans (by ring)

theorem b_deriv {x : S m d} {Y : ∀ p : S m d, V p}
    (hY : MDifferentiableAt (𝓡 (dim m d)) (𝓡 (dim m d)).tangent
      (fun p ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (dim m d))) p (Y p)) x)
    (v : V x) :
    mvfderiv (𝓡 (dim m d)) (fun p ↦ b G p (Y p)) x v =
      ⟪angular G (D x v), angular G (D x (Y x))⟫ +
      b G x (projConn (n := dim m d) Y x v) -
      ⟪D x (Y x), D x v⟫ * weight G x := by
  have hD := dInclField_mdifferentiableAt (n := dim m d) hY
  have hf := (((angular G).contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) _).comp x hD
  have he := Geometry.mfderiv_inner (n := dim m d) (A_diff G x) hf v
  refine he.trans ?_
  erw [A_deriv,angular_deriv G hD]
  change ⟪angular G (D x v), angular G (D x (Y x))⟫ +
    ⟪A G x, angular G (ambDeriv (n := dim m d) Y x v)⟫ = _
  rw [ambDeriv_gauss hY, map_sub, map_smul, inner_sub_right, real_inner_smul_right,
    roundInner_apply, real_inner_self_eq_norm_sq, ← add_sub_assoc]
  rfl

theorem cube_deriv (x : S m d) (v : V x) :
    mvfderiv (𝓡 (dim m d)) (fun p ↦ -(warp G p ^ 3)) x v =
      3 * warp G x^5 * b G x v := by
  have hf := ((hasDerivAt_id' (warp G x)).pow 3).neg
  have hd := mvfderiv_comp_eq_deriv_mul x hf.differentiableAt
    ((warp_smooth G).mdifferentiable (by simp) x) v
  rw [hf.deriv,warp_deriv] at hd
  exact hd.trans (by norm_num; ring)

set_option maxHeartbeats 850000 in
theorem hess_round (x : S m d) (v : V x) :
    hessFun (roundMetric (n := dim m d) (E := Ambient m d)) (warp G) x v v =
      warp G x ^ 3 * (‖D x v‖^2 * weight G x - ‖angular G (D x v)‖^2) +
      3 * warp G x ^ 5 * b G x v ^ 2 := by
  let g := roundMetric (n := dim m d) (E := Ambient m d)
  obtain ⟨Y,hY⟩ := ContMDiffSection.exists_eq_at (I := 𝓡 (dim m d))
    (F := EuclideanSpace ℝ (Fin (dim m d))) (V := (TangentSpace (𝓡 (dim m d)) : S m d → Type))
    (n := (⊤ : ℕ∞)) x v
  have hY' := Y.contMDiff.mdifferentiable (by simp) x
  have hθ := (cotangentCov_mvfderiv_smooth (warp_smooth G) x).mdifferentiableAt (by simp)
  have he := cotangentCov_dualPairing (leviCivitaConnection g) hθ hY' v
  have hD := dInclField_mdifferentiableAt (n := dim m d) hY'
  have hf := (((angular G).contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) _).comp x hD
  have hb : MDifferentiableAt (𝓡 (dim m d)) 𝓘(ℝ) (fun p ↦ b G p (Y p)) x :=
    (show Differentiable ℝ (fun p : Ambient m d × Ambient m d ↦ ⟪p.1,p.2⟫) from
        differentiable_inner).mdifferentiable (𝕜 := ℝ) _ |>.comp x ((A_diff G x).prodMk_space hf)
  have hcube : MDifferentiableAt (𝓡 (dim m d)) 𝓘(ℝ) (fun p ↦ -(warp G p ^ 3)) x :=
    (((warp_smooth G).mdifferentiable (by simp) x).pow 3).neg
  have hp : (fun p ↦ mvfderiv (𝓡 (dim m d)) (warp G) p (Y p)) =
      fun p ↦ -(warp G p ^ 3) * b G p (Y p) := funext fun p ↦ warp_deriv G p (Y p)
  rw [hessFun_eq_abstract _ (warp_smooth G), abstractHessian_apply]
  rw [hp, mvfderiv_mul_at v hcube hb, cube_deriv, b_deriv G hY', hY, warp_deriv,
    projConn_eq_metricCov hY', real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
  change _ = _ + -(warp G x ^ 3) * b G x (metricCov g Y x v) at he
  refine (eq_sub_of_add_eq he.symm).trans ?_
  ring
end Katz.Twist
