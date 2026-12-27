module

public import Shortest

@[expose] public section

/-! A sharp lower bound for total length at fixed spherical length P.
It is attained for each P between zero and R times the largest angle. -/
noncomputable section
open Set Real
namespace Katz
variable {m d : ℕ} (G : Model m d)

/-- Wind once while moving along a latitude in a maximal-angle plane. -/
def latitude (r : ℝ) (hr : r ∈ Icc 0 G.R) : Lift G where
  k := 1
  nz := one_ne_zero
  z j s := if j = G.top then phase (G.θ G.top) s * r else 0
  w i _ := if i = G.axis then √(G.R^2-r^2) else 0
  τ := id
  dz j s := if j = G.top then (G.θ G.top : ℂ) * Complex.I * phase (G.θ G.top) s * r else 0
  dw _ _ := 0
  v _ := 1
  zder := by
    intro j s
    by_cases h : j = G.top
    · simpa only [ite_eq_left h] using (phase_deriv (G.θ G.top) s).mul_const (r : ℂ)
    · simpa only [ite_eq_right h] using hasDerivAt_const s (0 : ℂ)
  wder _ s := hasDerivAt_const s _
  τder s := hasDerivAt_id s
  dzc := by
    intro j
    by_cases h : j = G.top <;> simp only [h, ↓reduceIte] <;> fun_prop
  dwc _ := continuous_const
  vc := continuous_const
  sphere := by
    intro s _
    have h := sub_nonneg.mpr (pow_le_pow_left₀ hr.1 hr.2 2)
    simp [apply_ite norm, ite_pow, Real.norm_eq_abs, sq_abs, sq_sqrt h]
  twist := by
    intro j
    by_cases h : j = G.top
    · subst j
      simp [phase]
    · simp [h]
  fixed _ := rfl
  winding := by simp

lemma latitude_lengths (r : ℝ) (hr : r ∈ Icc 0 G.R) :
    length horizontalSq (latitude G r hr) = r * G.θ G.top ∧
    length (stateMetric G) (latitude G r hr) ^ 2 =
      1 + (r * G.θ G.top)^4 / (1 + (r * G.θ G.top)^2) := by
  let p := r * G.θ G.top
  have hp : 0 ≤ p := mul_nonneg hr.1 (G.lo _)
  have hh (s) : (latitude G r hr).h s = p^2 := by
    simp [Lift.h, latitude, apply_ite norm, ite_pow, Real.norm_eq_abs, mul_pow, sq_abs, p,
      mul_comm]
  have hu (s) : (latitude G r hr).u s = p^2 := by
    simp [Lift.u, latitude, apply_ite norm, ite_pow, Real.norm_eq_abs, mul_pow, sq_abs, p,
      mul_comm]
  constructor
  · change (∫ s in (0 : ℝ)..1, √((latitude G r hr).h s)) = p
    simp_rw [hh, sqrt_sq hp]
    simp
  · change (∫ s in (0 : ℝ)..1, √((latitude G r hr).h s + (latitude G r hr).vert s))^2 =
      1 + p^4 / (1 + p^2)
    simp_rw [hh, Lift.vert, hu, show (latitude G r hr).v = fun _ ↦ (1 : ℝ) from rfl]
    simp only [intervalIntegral.integral_const, sub_zero, one_smul, one_pow]
    rw [sq_sqrt (by positivity)]
    field_simp
    ring

theorem pole_length : length (stateMetric G) (pole G) = 1 := by
  simp [length, stateMetric, Lift.state, pole]

theorem sharp_length_bound :
    (∀ c : Lift G, 1 + length horizontalSq c ^ 4 / (1 + length horizontalSq c ^ 2) ≤
      length (stateMetric G) c ^ 2) ∧
    (∀ P ∈ Icc (0 : ℝ) (G.R * G.θ G.top), ∃ c : Lift G, c.k = 1 ∧
      length horizontalSq c = P ∧ length (stateMetric G) c ^ 2 = 1 + P^4/(1+P^2)) := by
  constructor
  · intro c
    rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by positivity), show (4 : ℕ) = 2*2 by decide,
      pow_mul]
    exact c.length_deficit
  · intro P hP
    obtain ⟨r, hr, er⟩ : ∃ r ∈ Icc 0 G.R, r * G.θ G.top = P := by
      rcases (G.lo G.top).eq_or_lt with h|h
      · exact ⟨0, ⟨le_rfl,G.pos.le⟩, by rw [zero_mul]; symm; simpa [← h] using hP⟩
      exact ⟨P / G.θ G.top, ⟨div_nonneg hP.1 h.le, (div_le_iff₀ h).mpr hP.2⟩,
        div_mul_cancel₀ _ h.ne'⟩
    subst P
    exact ⟨latitude G r hr,rfl,latitude_lengths G r hr⟩

end Katz
