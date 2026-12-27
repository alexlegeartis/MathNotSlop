module

public import Length
public import Stable
public import Quadratic

@[expose] public section

/-! Ordinary and normalized infima of lengths, and the derivative for the
squared length infimum. Competitors need not have constant or positive speed. -/
noncomputable section
open Set Filter Real Topology
namespace Katz
variable {m d : ℕ} {G : Model m d}

theorem metric_rescale (G : Model m d) (x : State m d) (a : ℝ) :
    stateMetric G (x.rescale a) = a^2 * stateMetric G x := by
  simp only [stateMetric, State.rescale, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    ← Finset.mul_sum]
  ring

theorem ric_rescale (G : Model m d) (x : State m d) (a : ℝ) :
    stateRic G (x.rescale a) = a^2 * stateRic G x := by
  have hA : (∑ i, G.θ i ^ 2 * ‖a • x.dz i‖^2) = a^2 * ∑ i, G.θ i ^ 2 * ‖x.dz i‖^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hW : (∑ i, G.θ i ^ 2 * ((x.z i).re * (a • x.dz i).re +
      (x.z i).im * (a • x.dz i).im)) =
      a * ∑ i, G.θ i ^ 2 * ((x.z i).re * (x.dz i).re + (x.z i).im * (x.dz i).im) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have hu : 0 ≤ ∑ j, G.θ j ^ 2 * ‖x.z j‖ ^ 2 := by positivity
  simp only [stateRic, State.rescale, hW, hA]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum,
    mixed_formula _ _ _ _ hu]
  ring

theorem metric_speed (G : Model m d) : SpeedForm G (stateMetric G) where
  cont c := c.speed_cont.continuousOn
  pos c s _ := add_nonneg (c.h_nonneg s) (c.vert_nonneg s)
  hom c s _ := metric_rescale G (c.state s)

theorem initial_length (G : Model m d) : sys G (stateMetric G) = 1 := by
  have h := sys_sq (metric_speed G)
  have e : energy (G := G) (stateMetric G) = Lift.E := funext Lift.energy_eq
  rw [e, initial_minimum] at h
  have hn : 0 ≤ sys G (stateMetric G) := le_ciInf (length_nonneg _)
  nlinarith

theorem normalized_length (G : Model m d) :
    (⨅ c : Lift G, length (stateMetric G) c / |(c.k : ℝ)|) = stable G := by
  rw [weighted_length (metric_speed G) (fun k ↦ |(k : ℝ)|)
    (fun _ hk ↦ abs_pos.mpr (Int.cast_ne_zero.mpr hk))]
  have e : energy (G := G) (stateMetric G) = Lift.E := funext Lift.energy_eq
  simp only [e, sq_abs, stable]

theorem line_speed (G : Model m d) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), SpeedForm G (tangentLine G t) := by
  have hi : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hsmall (x : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), t*(2*x) < 1 :=
    (hi.mul_const (2*x)).eventually_lt_const (by simp)
  filter_upwards [self_mem_nhdsWithin, hsmall G.K, hsmall G.trace,
    (tangentLine_variation G).regular] with t ht hk hT hc
  have ht' : 0 < t := ht
  refine ⟨hc, ?_, ?_⟩
  · intro c s hs
    change 0 ≤ c.h s + c.vert s - 2*t*(c.Hric s + c.Vric s * c.vert s)
    have hh := mul_le_mul_of_nonneg_left (c.Hric_le s) ht'.le
    have hv := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (c.Vric_le s hs) (c.vert_nonneg s)) ht'.le
    linarith only [hh, hv, mul_le_mul_of_nonneg_right hk.le (c.h_nonneg s),
      mul_le_mul_of_nonneg_right hT.le (c.vert_nonneg s)]
  · intro c s _ a
    rw [tangentLine, metric_rescale, ric_rescale, tangentLine]
    ring

theorem length_derivative {g : ℝ → State m d → ℝ} (hg : InitialVariation G g)
    (h₀ : SpeedForm G (g 0)) (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), SpeedForm G (g t)) :
    HasDerivWithinAt (fun t ↦ sys G (g t)^2) (-4 * ∑ j, G.θ j ^ 2) (Ioi 0) 0 :=
  (variation_derivative hg).congr_of_eventuallyEq (h.mono fun _ ht ↦ sys_sq ht) (sys_sq h₀)

theorem length_line (G : Model m d) :
    HasDerivWithinAt (fun t ↦ sys G (tangentLine G t)^2)
      (-4 * ∑ j, G.θ j ^ 2) (Ioi 0) 0 := by
  have h : tangentLine G 0 = stateMetric G := by ext; simp [tangentLine]
  exact length_derivative (tangentLine_variation G) (h.symm ▸ metric_speed G) (line_speed G)

theorem length_quadratic {g v a : ℝ → State m d → ℝ} {L C : ℝ}
    (hg : TimeData G g v a L C) (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), SpeedForm G (g t)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |sys G (g t)^2 - (1 - 4*t*∑ j, G.θ j ^ 2)| ≤ (C + (2*G.K + C)^2)*t^2 := by
  filter_upwards [quadratic_estimate hg, h] with t ht hs
  rw [sys_sq hs]; exact ht

end Katz
