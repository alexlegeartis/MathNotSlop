module

public import WarpDerivative
public import TangentFrame
public import DifferentialGeometry.Geometry.Operator.HessianAlgebra

@[expose] public section

noncomputable section
open Real Set Module Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff RealInnerProductSpace
namespace Katz.Twist
variable {m d : ℕ} (G : Model m d)

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

variable [NeZero m]

def curvature (x : Cover m d) (w : TV x) :=
  (coverMetric G).inner x (riemannOp (leviCivitaConnection (coverMetric G)) x
    w (ver x) (ver x)) w

theorem curvature_vert (x : Cover m d) (a : ℝ) : curvature G x (a • ver x) = 0 := by
  let w := a • ver x
  let v := riemannOp (leviCivitaConnection (coverMetric G)) x w (ver x) (ver x)
  have h := riemannOp_metric_skew (coverMetric G) x w (ver x) (ver x) (ver x)
  rw [(coverMetric G).symm] at h
  have he : (coverMetric G).inner x v (ver x) = 0 := by
    change (coverMetric G).inner x (ver x) v + (coverMetric G).inner x (ver x) v = 0 at h
    rw [(coverMetric G).symm]
    linarith
  change (coverMetric G).inner x v (a • ver x) = _
  rw [map_smul,he,smul_zero]

theorem curvature_hor (x : Cover m d) (v : SV x.1) :
    curvature G x (hor x v) =
      -(warp G x.1) * (warp G x.1^3 * (‖D x.1 v‖^2 * weight G x.1 - ‖angular G (D x.1 v)‖^2)
      + 3 * warp G x.1^5 * b G x.1 v ^ 2) := by
  have h := metricRm04StandardAt_warpedProduct_real_mixed (baseMetric G) (warp G)
    (warp_smooth G) (warp_pos G) x.1 x.2 v
  erw [eq_inner_riem,baseMetric,hessFun_scaleMetric,hess_round] at h
  unfold curvature
  rw [(coverMetric G).symm]
  exact h

theorem curvature_le (x : Cover m d) (v : SV x.1) :
    curvature G x (hor x v) ≤ warp G x.1 ^ 2 * ‖angular G (D x.1 v)‖^2 := by
  have h := warp_pos G x.1
  have hu : 0 ≤ weight G x.1 := sq_nonneg _
  have hf : warp G x.1 ^ 2 ≤ 1 := by rw [warp_sq]; exact inv_le_one_of_one_le₀ (by linarith)
  rw [curvature_hor]
  calc
    _ ≤ warp G x.1 ^ 4 * ‖angular G (D x.1 v)‖^2 := by
      have h₁ : 0 ≤ warp G x.1 ^ 4 * ‖D x.1 v‖^2 * weight G x.1 := by positivity
      have h₂ : 0 ≤ warp G x.1 ^ 6 * b G x.1 v^2 := by positivity
      linear_combination h₁ + 3*h₂
    _ ≤ _ := by
      rw [show (4 : ℕ) = 2+2 from rfl, pow_add]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) hf) (sq_nonneg _)

omit [NeZero m] in
theorem north_zero : A G (north G) = 0 := by
  apply ambient_ext <;> intro i <;> simp [A,angular,north]

theorem curvature_north (r : ℝ) (v : SV (north G)) :
    curvature G (north G,r) (hor (north G,r) v) = ‖angular G (D (north G) v)‖^2 := by
  have hu : weight G (north G) = 0 := by
    change ‖A G (north G)‖^2 = _
    rw [north_zero,norm_zero]; norm_num
  rw [curvature_hor]
  simp only [warp_north,hu,b,north_zero,inner_zero_left]
  ring

omit [NeZero m] in
theorem trace_weight (B : OB m d) :
    ∑ i, ‖angular G (G.R⁻¹ • B i)‖ ^ 2 = G.trace := by
  have h : ∀ i, ‖angular G (G.R⁻¹ • B i)‖^2 = (G.R⁻¹)^2 * ‖angular G (B i)‖^2 := by
    intro i
    rw [map_smul, norm_smul, mul_pow,Real.norm_eq_abs,sq_abs]
  simp_rw [h]
  rw [← Finset.mul_sum,angular_sum]
  have := G.pos.ne'
  field_simp

theorem vertical_le (x : Cover m d) :
    ricciTensor (coverMetric G) x (ver x) (ver x) ≤ warp G x.1 ^ 2 * G.trace := by
  obtain ⟨B,hB⟩ := adapted x.1
  rw [trace_frame (x := x) G hB, ← trace_weight G B, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change curvature G x (frame G hB i) ≤ _
  by_cases hi : i = 0
  · rw [frame,dite_eq_left hi,curvature_vert]; positivity
  · rw [frame,dite_eq_right hi]
    have hl := curvature_le G x (vec G hB i hi)
    rwa [D,vec_apply] at hl

theorem vertical_north (r : ℝ) :
    ricciTensor (coverMetric G) (north G,r) (ver (north G,r)) (ver (north G,r)) = G.trace := by
  obtain ⟨B,hB⟩ := adapted (north G)
  rw [trace_frame (x := (north G,r)) G hB, ← trace_weight G B]
  apply Finset.sum_congr rfl
  intro i _
  change curvature G (north G,r) (frame G hB i) = _
  by_cases hi : i = 0
  · subst i
    rw [frame,dite_eq_left rfl,curvature_vert,map_smul,hB]
    change 0 = ‖G.R⁻¹ • A G (north G)‖^2
    rw [north_zero,smul_zero,norm_zero]; norm_num
  · erw [frame,dite_eq_right hi,curvature_north,D,vec_apply (x := (north G,r)) G hB i hi]

end Katz.Twist
