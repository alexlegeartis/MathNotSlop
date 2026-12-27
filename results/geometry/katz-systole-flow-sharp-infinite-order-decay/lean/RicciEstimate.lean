module

public import VerticalRicci
public import OnTwist
public import Reflection

@[expose] public section

noncomputable section
open Real Set Module Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff RealInnerProductSpace
namespace Katz.Twist
variable {m d : ℕ} (G : Model m d)

open DifferentialGeometry.Geometry.Curvature
variable [NeZero m] {T : ℝ} {g : ℝ → MetricOn G}

theorem ricci_bound (h : Flow.Solution (initial G) g T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : Cover m d) (v : TV x),
      ricciTensor (coverMetric G) x v v ≤
        K * (coverMetric G).inner x (hor x v.1) (hor x v.1) +
        G.trace * (warp G x.1^2 * v.2^2) := by
  obtain ⟨K,hK,hb⟩ := h.ricci_bound
  refine ⟨K,hK,fun x v ↦ ?_⟩
  rw [ric_split]
  apply add_le_add
  · rw [← initial_pull,ricciTensor_localPullMetric,localPullMetric_inner]
    exact hb _ _
  · exact (mul_le_mul_of_nonneg_left (vertical_le G x) (sq_nonneg v.2)).trans_eq (by ring)

end Katz.Twist
