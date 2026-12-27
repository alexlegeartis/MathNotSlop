module

public import Slope

@[expose] public section

/-! First variation before integration. The hypotheses of the transfer result
are pointwise on velocities and do not assert any systolic conclusion. -/
noncomputable section
open Set Filter Topology intervalIntegral
namespace Katz
variable {m d : ℕ} {G : Model m d}

/-- A position and velocity on the cover, in ambient coordinates. -/
structure State (m d : ℕ) where
  z : Fin m → ℂ
  w : Fin d → ℝ
  τ : ℝ
  dz : Fin m → ℂ
  dw : Fin d → ℝ
  v : ℝ

namespace Lift
variable (c : Lift G)

def state (s : ℝ) : State m d :=
  ⟨fun i ↦ c.z i s, fun i ↦ c.w i s, c.τ s, fun i ↦ c.dz i s, fun i ↦ c.dw i s, c.v s⟩

def speedSq (s : ℝ) := c.h s + c.vert s

lemma speed_cont : Continuous c.speedSq := c.hc.add c.vertc

lemma energy_eq : (∫ s in (0 : ℝ)..1, c.speedSq s) = c.E :=
  integral_add (c.hc.intervalIntegrable _ _) (c.vertc.intervalIntegrable _ _)

lemma affine_eq (t : ℝ) :
    (∫ s in (0 : ℝ)..1, c.speedSq s - 2*t*c.ric s) = affine t c := by
  rw [integral_sub (c.speed_cont.intervalIntegrable _ _)
      (show IntervalIntegrable (fun s ↦ 2*t*c.ric s) MeasureTheory.volume 0 1 from
        (continuous_const.mul c.ric_cont).intervalIntegrable _ _),
    integral_const_mul, energy_eq]
  rfl

end Lift

def energy (g : State m d → ℝ) (c : Lift G) := ∫ s in (0 : ℝ)..1, g (c.state s)

/-- A uniform first-order expansion on the tangent vectors of lifted paths,
with the negative twice warped Ricci expression as coefficient. -/
structure InitialVariation (G : Model m d) (g : ℝ → State m d → ℝ) : Prop where
  initial : ∀ (c : Lift G) s, s ∈ Icc (0 : ℝ) 1 → g 0 (c.state s) = c.speedSq s
  regular : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ c : Lift G,
    ContinuousOn (fun s ↦ g t (c.state s)) (Icc 0 1)
  expansion : ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (c : Lift G) s, s ∈ Icc (0 : ℝ) 1 →
      |g t (c.state s) - (c.speedSq s - 2*t*c.ric s)| ≤ t * |ε t| * c.speedSq s

theorem energy_error {g : State m d → ℝ} {t e : ℝ} (c : Lift G)
    (hreg : ContinuousOn (fun s ↦ g (c.state s)) (Icc 0 1))
    (ht : ∀ s, s ∈ Icc (0 : ℝ) 1 →
      |g (c.state s) - (c.speedSq s - 2*t*c.ric s)| ≤ t * e * c.speedSq s) :
    |energy g c - affine t c| ≤ t * e * c.E := by
  have hb : IntervalIntegrable (fun s ↦ t * e * c.speedSq s) MeasureTheory.volume 0 1 :=
    (continuous_const.mul c.speed_cont).intervalIntegrable _ _
  have ha : IntervalIntegrable (fun s ↦ c.speedSq s - 2*t*c.ric s) MeasureTheory.volume 0 1 :=
    (c.speed_cont.sub (continuous_const.mul c.ric_cont)).intervalIntegrable _ _
  have h := norm_integral_le_of_norm_le (f := fun s ↦
    g (c.state s) - (c.speedSq s - 2*t*c.ric s)) zero_le_one
    (MeasureTheory.ae_of_all _ (fun s hs ↦ by
      rw [Real.norm_eq_abs]
      exact ht s ⟨hs.1.le, hs.2⟩)) hb
  rw [Real.norm_eq_abs, integral_sub (hreg.intervalIntegrable_of_Icc zero_le_one) ha,
    integral_const_mul, c.energy_eq, c.affine_eq] at h
  exact h

theorem variation_derivative {g : ℝ → State m d → ℝ} (hg : InitialVariation G g) :
    HasDerivWithinAt (fun t ↦ least (G := G) (energy (g t)))
      (-4 * ∑ j, G.θ j ^ 2) (Ioi 0) 0 := by
  obtain ⟨ε, hε,hr⟩ := hg.expansion
  refine least_derivative (fun t ↦ energy (g t)) ?_ ε hε ?_
  · funext c
    unfold energy
    rw [← c.energy_eq]
    apply integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun s hs ↦ hg.initial c s hs
  · filter_upwards [hg.regular, hr] with t hreg ht
    intro c
    exact energy_error c (hreg c) (ht c)

/-- Explicit evaluation on states. The kinematic data are independent of
the choice of path used to supply a velocity. -/
def stateMetric (G : Model m d) (x : State m d) :=
  (∑ i, ‖x.dz i‖^2) + (∑ i, x.dw i ^ 2) +
    x.v^2 / (1 + ∑ i, G.θ i ^ 2 * ‖x.z i‖^2)

def stateRic (G : Model m d) (x : State m d) :=
  let u := ∑ j, G.θ j ^ 2 * ‖x.z j‖^2
  let h := (∑ i, ‖x.dz i‖^2) + (∑ i, x.dw i ^ 2)
  let A := ∑ i, G.θ i ^ 2 * ‖x.dz i‖^2
  let W := ∑ i, G.θ i ^ 2 * ((x.z i).re * (x.dz i).re + (x.z i).im * (x.dz i).im)
  let p : Axes m d → ℝ := fun
    | .inl (.inl i) => (x.z i).re
    | .inl (.inr i) => (x.z i).im
    | .inr i => x.w i
  G.roundRic*h + mixed u (h/G.R^2) W A +
    (∑ i, projected u (G.R^2) (p i) (G.eigen i)) * (x.v^2/(1+u))

def tangentLine (G : Model m d) (t : ℝ) (x : State m d) :=
  stateMetric G x - 2*t*stateRic G x

theorem tangentLine_variation (G : Model m d) : InitialVariation G (tangentLine G) where
  initial := by intro c s _; rw [tangentLine, mul_zero, zero_mul, sub_zero]; rfl
  regular := Eventually.of_forall fun t c ↦
    (show Continuous (fun s ↦ c.speedSq s - 2*t*c.ric s) from
      c.speed_cont.sub (continuous_const.mul c.ric_cont)).continuousOn
  expansion := by
    refine ⟨fun _ ↦ 0, tendsto_const_nhds, Eventually.of_forall fun t c s _ ↦ ?_⟩
    change |c.speedSq s - 2*t*c.ric s - (c.speedSq s - 2*t*c.ric s)| ≤ _
    simp

end Katz
