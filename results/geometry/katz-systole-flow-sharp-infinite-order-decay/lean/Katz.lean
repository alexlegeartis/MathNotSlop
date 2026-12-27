module

public import ActualFlow
public import SharpFlow
public import Latitude
public import Tensor

@[expose] public section

/-! The intrinsic results of Theorem 1 are in SharpFlow.lean.
The declarations below retain the original independent covering calculations.
See README.md for the geometric identifications and the scope of the check. -/

noncomputable section
open Filter Set Real Topology
namespace Katz
variable {m d : ℕ}

theorem initial_energy (G : Model m d) (c : Lift G) :
    energy (stateMetric G) c = c.E := c.energy_eq

/-- The explicit construction with its exact directional derivative.
All conclusions are for the energies and curves defined in this package. -/
theorem lifted_realization (G : Model m d) :
    least (G := G) (energy (stateMetric G)) = 1 ∧
    (∀ c : Lift G, ¬ IsOfFinOrder c.loopClass) ∧
    (∀ c : Lift G, c.E = 1 ↔ c.Vertical) ∧
    (∀ c : Lift G, c.E = 1 →
      (∀ a : FundamentalGroup Circle1 ↑(c.τ 0), ∃ n : ℤ, c.circleClass ^ n = a) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, c.ric s = 2 * ∑ j, G.θ j ^ 2) ∧
    stable G = 1 / √(1 + G.R^2 * (G.θ G.top)^2) ∧
    HasDerivWithinAt (fun t ↦ least (G := G) (energy (tangentLine G t)))
      (-4 * ∑ j, G.θ j ^ 2) (Ioi 0) 0 := by
  refine ⟨?_, Lift.infinite_order, Lift.min_iff, ?_, stable_formula G,
    variation_derivative (tangentLine_variation G)⟩
  · rw [funext (initial_energy G), initial_minimum]
  · exact fun c e ↦ ⟨c.circle_generator e, fun _ hs ↦ c.active_ric e hs⟩

/-- The length infimum, including curves which stop or change speed. -/
theorem length_realization (G : Model m d) :
    sys G (stateMetric G) = 1 ∧ length (stateMetric G) (pole G) = 1 ∧
    (∀ c : Lift G, ¬ IsOfFinOrder c.loopClass) ∧
    (∀ c : Lift G, length (stateMetric G) c = 1 →
      (c.k = 1 ∨ c.k = -1) ∧
      (∀ a : FundamentalGroup Circle1 ↑(c.τ 0), ∃ n : ℤ, c.circleClass ^ n = a) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (∀ j, c.z j s = c.z j 0) ∧ (∀ j, c.w j s = c.w j 0) ∧
        (∀ j, G.θ j ≠ 0 → c.z j s = 0)) ∧
    (⨅ c : Lift G, length (stateMetric G) c / |(c.k : ℝ)|) =
      1 / √(1 + G.R^2 * (G.θ G.top)^2) ∧
    HasDerivWithinAt (fun t ↦ sys G (tangentLine G t)^2)
      (-4 * ∑ j, G.θ j ^ 2) (Ioi 0) 0 :=
  ⟨initial_length G, pole_length G, Lift.infinite_order, Lift.shortest,
    (normalized_length G).trans (stable_formula G), length_line G⟩

/-- Every dimension and every permitted list is covered. -/
theorem prescribed_angles (n : ℕ) (hn : 3 ≤ n)
    (θ : Fin ((n-1)/2) → ℝ) (hθ : ∀ j, θ j ∈ Icc (0 : ℝ) π)
    (R : ℝ) (hR : 0 < R) (hsmall : ∀ j, R * θ j ≤ 1) :
    ∃ G : Model ((n-1)/2) (n - 2*((n-1)/2)), G.θ = θ ∧ G.R = R ∧
      sys G (stateMetric G) = 1 ∧
      (∀ c : Lift G, ¬ IsOfFinOrder c.loopClass) ∧
      (∀ c : Lift G, length (stateMetric G) c = 1 →
        (c.k = 1 ∨ c.k = -1) ∧
        (∀ a : FundamentalGroup Circle1 ↑(c.τ 0), ∃ k : ℤ, c.circleClass ^ k = a) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, (∀ j, c.z j s = c.z j 0) ∧ (∀ j, c.w j s = c.w j 0) ∧
          (∀ j, G.θ j ≠ 0 → c.z j s = 0)) ∧
      stable G = 1 / √(1 + R^2 * (θ G.top)^2) ∧
      HasDerivWithinAt (fun t ↦ sys G (tangentLine G t)^2)
        (-4 * ∑ j, θ j ^ 2) (Ioi 0) 0 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ θ
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let G : Model ((n-1)/2) (n - 2*((n-1)/2)) :=
    ⟨θ, fun j ↦ (hθ j).1, fun j ↦ (hθ j).2, i, fun j ↦ hi j (Finset.mem_univ _),
      ⟨0, by omega⟩, R, hR, hsmall i⟩
  exact ⟨G, rfl, rfl, initial_length G, Lift.infinite_order, Lift.shortest,
    stable_formula G, length_line G⟩

/-- Maximal angles with an arbitrarily small positive stable gap. -/
theorem extremal_gap (n : ℕ) (hn : 3 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : Model ((n-1)/2) (n - 2*((n-1)/2)), (∀ j, G.θ j = π) ∧
      sys G (stateMetric G) = 1 ∧
      (∀ c : Lift G, ¬ IsOfFinOrder c.loopClass) ∧
      0 < 1 - stable G ∧ 1 - stable G < δ ∧
      HasDerivWithinAt (fun t ↦ sys G (tangentLine G t)^2)
        (-4 * π^2 * (((n-1)/2 : ℕ) : ℝ)) (Ioi 0) 0 := by
  have hi : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := (hi.mul_const π).eventually_lt_const (show 0 * π < 1 by simp)
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨R, hR, hb, hg⟩ := (hpos.and (ht.and ((gap_limit π).eventually_lt_const hδ))).exists
  obtain ⟨G, hθ, _, he, hinf, _, hs, hd⟩ := prescribed_angles n hn (fun _ ↦ π)
    (fun _ ↦ ⟨pi_pos.le, le_rfl⟩) R hR (fun _ ↦ hb.le)
  refine ⟨G, fun j ↦ congrFun hθ j, he, hinf, ?_, by rw [hs]; exact hg, ?_⟩
  · rw [hs, sub_pos, div_lt_one (by positivity), Real.lt_sqrt zero_le_one]
    have hh : 0 < R^2 * π^2 := by positivity
    linarith
  · simpa [mul_assoc, mul_comm, mul_left_comm] using hd

#print axioms Katz.lifted_realization
#print axioms Katz.length_realization
#print axioms Katz.length_derivative
#print axioms Katz.length_quadratic
#print axioms Katz.Lift.length_deficit
#print axioms Katz.sharp_length_bound
#print axioms Katz.prescribed_angles
#print axioms Katz.extremal_gap
#print axioms Katz.variation_derivative
#print axioms Katz.tensor_derivative
#print axioms Katz.quadratic_estimate
#print axioms Katz.Lift.warp_critical
#print axioms Katz.Lift.return_block
#print axioms Katz.deck_isometry

end Katz

#print axioms Katz.Twist.prescribed_ricci_flow
#print axioms Katz.Twist.half_turn_decay
#print axioms Katz.Twist.realization
#print axioms Katz.Twist.initial_geometry
#print axioms Katz.Twist.systole_estimate
#print axioms Katz.Twist.systole_derivative
#print axioms Katz.Twist.projects_onto
#print axioms Katz.Twist.cyclic_value
#print axioms Katz.Twist.normal_iff
#print axioms Katz.Twist.Up.holonomy
#print axioms Katz.Twist.Up.field_parallel
#print axioms Katz.Twist.rot_plane
#print axioms Katz.Twist.pole_geodesic
#print axioms Katz.Twist.vertical_le
#print axioms Katz.Twist.vertical_north
#print axioms Katz.Twist.mixed_zero
#print axioms Katz.Flow.Solution.taylor
#print axioms DifferentialGeometry.RicciFlow.ricci_flow_short_time_existence
