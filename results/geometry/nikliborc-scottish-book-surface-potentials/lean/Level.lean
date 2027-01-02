import Base
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.InnerProductSpace.Calculus

open Set Metric MeasureTheory Real
noncomputable section
namespace NP
def levelSet (R : ℝ) (F : V → ℝ) : Set V :=
  closedBall 0 R ∩ {x | F x ≤ 1}

/-- Classical regular-level-set geometry (implicit function theorem and
  positivity of the Hessian on tangent directions), applied to a strongly
  convex smooth function on a closed ball, with the level strictly below
  the values on the sphere and above a value in the open ball. -/
def RegularLevelGeometry : Prop :=
  ∀ (R m : ℝ) (F : V → ℝ), 0 < R → 0 < m →
  ContDiff ℝ (⊤ : ℕ∞) F → StrongConvexOn (closedBall 0 R) m F →
  (∀ x ∈ sphere (0 : V) R, 1 < F x) →
  (∃ x ∈ ball (0 : V) R, F x < 1) →
  GoodBody (levelSet R F) ∧
  interior (levelSet R F) = {x | x ∈ ball (0 : V) R ∧ F x < 1} ∧
  frontier (levelSet R F) = {x | x ∈ ball (0 : V) R ∧ F x = 1}

/-- Uniform stability of strong convexity on a compact ball for a smooth
  polynomial-in-parameter perturbation, from the Hessian criterion and the
  maximum of the two continuous Hessian operator norms on that ball. -/
def Stability : Prop :=
  ∀ (R m : ℝ) (f g h : V → ℝ), 0 < R → 0 < m →
    ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) g → ContDiff ℝ (⊤ : ℕ∞) h →
    StrongConvexOn (closedBall 0 R) m f →
    ∃ ε > 0, ∀ t : ℝ, |t| < ε →
      StrongConvexOn (closedBall 0 R) (m/2) (fun x => f x + t*g x + t^2*h x)

theorem coords_le (x : V) (R : ℝ) (hR : 0 ≤ R) (hx : ‖x‖ ≤ R) (i : Fin 3) : |x i| ≤ R := by
  have hn := norm_sq x
  have hh : ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x]
  have hi : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    fin_cases i
    · change x 0 ^ 2 ≤ ‖x‖^2
      nlinarith [sq_nonneg (x 1),sq_nonneg (x 2)]
    · change x 1 ^ 2 ≤ ‖x‖^2
      nlinarith [sq_nonneg (x 0),sq_nonneg (x 2)]
    · change x 2 ^ 2 ≤ ‖x‖^2
      nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
  have he := sq_abs (x i)
  by_contra! h
  nlinarith [abs_nonneg (x i)]

def qnorm (x : V) : ℝ := ‖x‖^2
theorem qnorm_smooth : ContDiff ℝ (⊤ : ℕ∞) qnorm := by
  exact contDiff_norm_sq ℝ
theorem qnorm_strong (R : ℝ) : StrongConvexOn (closedBall (0 : V) R) 2 qnorm := by
  rw [strongConvexOn_iff_convex]
  have he : (fun x : V => qnorm x - 2 / (2 : ℝ) * ‖x‖ ^ 2) = fun _ => 0 := by
    funext x; simp [qnorm]
  rw [he]
  exact convexOn_const 0 (convex_closedBall _ _)

theorem level_inside {R : ℝ} {F : V → ℝ}
    (h : ∀ x ∈ sphere (0 : V) R, 1 < F x) {x : V} (hx : x ∈ levelSet R F) :
    ‖x‖ < R := by
  have hb : ‖x‖ ≤ R := by simpa [levelSet, dist_zero_right] using hx.1
  by_contra! hc
  have he : ‖x‖ = R := le_antisymm hb hc
  have hf := h x (by simpa [dist_zero_right] using he)
  exact (not_lt_of_ge hx.2) hf

end NP
