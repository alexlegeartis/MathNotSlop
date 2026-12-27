module

public import TwistMetric
public import RealFlow
public import DifferentialGeometry.Geometry.Curvature.LocalPullbackRicci

@[expose] public section

noncomputable section
open Real Set Module Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff RealInnerProductSpace
namespace Katz.Twist
variable {m d : ℕ} (G : Model m d)

open DifferentialGeometry.Geometry.Curvature
variable [NeZero m]

abbrev MetricOn := SmoothRiemannianMetric (model m d) (Space G)

theorem flow_exists : ∃ (T : ℝ) (g : ℝ → MetricOn G), Flow.Solution (initial G) g T := by
  let _ : NeZero (finrank ℝ (EuclideanSpace ℝ (Fin (dim m d)) × ℝ)) :=
    ⟨by rw [finrank_prod,Module.finrank_self]; omega⟩
  exact Flow.exists_solution (initial G)

def upMetric (q : MetricOn G) := localPullMetric q (proj G) (proj_local G)

theorem up_taylor {T : ℝ} {g : ℝ → MetricOn G} (h : Flow.Solution (initial G) g T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 (T/2), ∀ (x : Cover m d) (v : TangentSpace (model m d) x),
      |(upMetric G (g t)).inner x v v -
          ((coverMetric G).inner x v v - 2*t*ricciTensor (coverMetric G) x v v)| ≤
        C * (coverMetric G).inner x v v * t^2 := by
  obtain ⟨C,hC,hb⟩ := h.taylor
  refine ⟨C,hC,fun t ht x v ↦ ?_⟩
  rw [← initial_pull,ricciTensor_localPullMetric,upMetric,localPullMetric_inner,
    localPullMetric_inner]
  exact hb t ht _ _
end Katz.Twist
