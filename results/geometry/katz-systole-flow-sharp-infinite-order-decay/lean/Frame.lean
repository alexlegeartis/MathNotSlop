module

public import Generator
public import Variation
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-! The isometry identifying the ends, and what it does to a constant
horizontal field along a minimizing lift. -/
noncomputable section
open Set Real
namespace Katz
variable {m d : ℕ} (G : Model m d)

/-- Action on positions and velocities in the covering coordinates. -/
def deck (k : ℤ) (x : State m d) : State m d :=
  ⟨fun j ↦ phase (k * G.θ j) 1 * x.z j, x.w, x.τ + k,
   fun j ↦ phase (k * G.θ j) 1 * x.dz j, x.dw, x.v⟩

theorem deck_add (a b : ℤ) (x : State m d) : deck G a (deck G b x) = deck G (a+b) x := by
  simp [deck, ← mul_assoc, phase_add, add_mul, add_comm]
  ring

theorem deck_free (k : ℤ) (x : State m d) : deck G k x = x ↔ k = 0 := by
  constructor
  · intro h
    have t : x.τ + k = x.τ := congrArg State.τ h
    exact Int.cast_eq_zero.mp (show (k : ℝ) = 0 by linarith)
  · intro h
    simp [h, deck, phase]

theorem deck_isometry (k : ℤ) (x : State m d) :
    stateMetric G (deck G k x) = stateMetric G x := by
  simp [stateMetric, deck]

theorem metric_positive (x : State m d)
    (hx : (∃ j, x.dz j ≠ 0) ∨ (∃ j, x.dw j ≠ 0) ∨ x.v ≠ 0) : 0 < stateMetric G x := by
  unfold stateMetric
  rcases hx with ⟨j,hj⟩ | ⟨j,hj⟩ | hj
  · have hp : 0 < ∑ i, ‖x.dz i‖^2 := Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨j, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hj)⟩
    positivity
  · have hp : 0 < ∑ i, x.dw i ^ 2 := Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hj⟩
    positivity
  · have hp := sq_pos_of_ne_zero hj
    positivity

namespace Lift
variable {G} (c : Lift G)

lemma weight_zero (he : c.E = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : c.u s = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : G.θ j = 0
  · simp [hj]
  · simp [((c.vertical_of_min he).2 s hs).2.2.1 j hj]

/-- All first derivatives of the vertical coefficient vanish there, even in
ambient directions, so its differential on the sphere is zero. -/
theorem warp_critical (he : c.E = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (X : Fin m → ℂ) :
    HasDerivAt (fun r : ℝ ↦ 1 / (1 + ∑ j, G.θ j ^ 2 * ‖c.z j s + r • X j‖^2)) 0 0 := by
  let f := fun (j : Fin m) (r : ℝ) ↦ G.θ j ^ 2 * ‖c.z j s + r • X j‖^2
  have h (j) : HasDerivAt (f j) 0 0 := by
    have t := ((((hasDerivAt_id' (0 : ℝ)).smul_const (X j)).const_add
      (c.z j s)).norm_sq).const_mul (G.θ j ^ 2)
    by_cases hj : G.θ j = 0
    · simpa [hj, f] using t
    · simpa [((c.vertical_of_min he).2 s hs).2.2.1 j hj, f] using t
  have t := HasDerivAt.sum (u := Finset.univ) (A := f) (A' := fun _ ↦ 0) (fun j _ ↦ h j)
  have t' : HasDerivAt (fun r ↦ 1 + ∑ j, f j r) 0 0 := by
    simpa [Finset.sum_apply] using t.const_add 1
  have nz : 1 + ∑ j, f j 0 ≠ 0 := by unfold f; positivity
  simpa [f] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div t' nz

/-- Returning a constant lifted normal field by the inverse deck map has
signed angle -kθ in plane j and fixes the real block. -/
theorem return_block (he : c.E = 1) (j : Fin m) (x : State m d) :
    (deck G (-c.k) x).dz j = phase (-(c.k : ℝ) * G.θ j) 1 * x.dz j ∧
    (deck G (-c.k) x).dw = x.dw ∧
    |-(c.k : ℝ) * G.θ j| = G.θ j ∧
    (-(c.k : ℝ) * G.θ j = 0 ∨ c.z j 0 = 0) := by
  refine ⟨by simp [deck], rfl, ?_, ?_⟩
  · rcases (c.vertical_of_min he).1 with h|h <;> simp [h, abs_of_nonneg (G.lo j)]
  · by_cases hj : G.θ j = 0
    · exact .inl (by simp [hj])
    · exact .inr (((c.vertical_of_min he).2 0 (by simp)).2.2.1 j hj)

theorem active_ric (he : c.E = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    c.ric s = G.trace := by
  obtain ⟨hk,ht⟩ := c.vertical_of_min he
  obtain ⟨hz,hw,hθ,hv⟩ := ht s hs
  have hp : ∀ i, G.eigen i * c.coord s i = 0 := by
    rintro ((i|i)|i)
    · by_cases h : G.θ i = 0
      · simp [Model.eigen, h]
      · simp [Model.eigen, coord, hθ i h]
    · by_cases h : G.θ i = 0
      · simp [Model.eigen, h]
      · simp [Model.eigen, coord, hθ i h]
    · simp [Model.eigen]
  have hu := c.weight_zero he hs
  rw [ric, Hric, mixed_formula _ _ _ _ (c.u_nonneg s), Vric_formula _ _ hs]
  rcases hk with hk|hk <;> simp [hu, h, hz, hw, W, A, hp, vert, hv, hk]

end Lift
end Katz
