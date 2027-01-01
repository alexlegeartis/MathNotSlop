import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
open Metric Set
open scoped NNReal
theorem box_fix {X : Type*} [MetricSpace X] [CompleteSpace X]
    (T : X → X) (c : X) (r : ℝ) (hr : 0 ≤ r) (K : ℝ≥0) (hk : K < 1)
    (lip : ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r,
      dist (T x) (T y) ≤ (K : ℝ) * dist x y)
    (h0 : dist (T c) c ≤ r - (K : ℝ) * r) :
    ∃ x ∈ closedBall c r, T x = x := by
  have hc : c ∈ closedBall c r := mem_closedBall_self hr
  have hm : MapsTo T (closedBall c r) (closedBall c r) := by
    intro x hx
    apply mem_closedBall.mpr
    have h := (lip x hx c hc).trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) K.coe_nonneg)
    linarith [dist_triangle (T x) (T c) c]
  have hK : ContractingWith K (hm.restrict T _ _) :=
    ⟨hk, LipschitzWith.of_dist_le_mul fun x y => lip x.val x.property y.val y.property⟩
  obtain ⟨x,hx,hfix,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hm hK hc (edist_ne_top _ _)
  exact ⟨x,hx,hfix⟩
