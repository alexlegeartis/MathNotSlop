module

public import Minima

@[expose] public section

/-! Exact stable value using simultaneous rotation and translation. -/
noncomputable section
open Set Real intervalIntegral Filter Topology
namespace Katz
variable {m d : ℕ} (G : Model m d)

/-- Stable generator length in the cyclic cover, via normalized energies. -/
def stable := √(⨅ c : Lift G, c.E / (c.k : ℝ)^2)

theorem normalized_lower (c : Lift G) :
    1 / (1 + G.U) ≤ c.E / (c.k : ℝ)^2 := by
  have hk := (Int.cast_ne_zero (α := ℝ)).mpr c.nz
  rw [le_div_iff₀ (sq_pos_of_ne_zero hk), div_mul_eq_mul_div, one_mul]
  exact le_trans (div_le_div_of_nonneg_left (sq_nonneg _) (by linarith [c.q_nonneg])
    (add_le_add_right c.q_le _)) (c.vertical.trans (le_add_of_nonneg_left c.H_nonneg))

def turn (k : ℤ) := Complex.arg (phase (k * G.θ G.top) 1)

lemma turn_spec (k : ℤ) : phase (turn G k) 1 = phase (k * G.θ G.top) 1 := by
  have h := Complex.norm_mul_exp_arg_mul_I (phase (k * G.θ G.top) 1)
  rw [norm_phase, Complex.ofReal_one, one_mul] at h
  unfold turn
  change Complex.exp (↑(_ * (1 : ℝ)) * Complex.I) = _
  rwa [mul_one]

/-- A constant-speed helix in a plane attaining the largest angle. -/
def helix (k : ℤ) (hk : k ≠ 0) : Lift G where
  k := k
  nz := hk
  z := fun j s ↦ if j = G.top then phase (turn G k) s * G.R else 0
  w := fun _ _ ↦ 0
  τ := fun s ↦ k * s
  dz := fun j s ↦ if j = G.top then
    (turn G k : ℂ) * Complex.I * phase (turn G k) s * G.R else 0
  dw := fun _ _ ↦ 0
  v := fun _ ↦ k
  zder := by
    intro j s
    by_cases h : j = G.top
    · simpa only [ite_eq_left h] using (phase_deriv (turn G k) s).mul_const (G.R : ℂ)
    · simpa only [ite_eq_right h] using hasDerivAt_const s (0 : ℂ)
  wder := fun _ s ↦ hasDerivAt_const s _
  τder := fun s ↦ by simpa using (hasDerivAt_id' s).const_mul (k : ℝ)
  dzc := by
    intro j
    by_cases h : j = G.top <;> simp only [h, ↓reduceIte] <;> fun_prop
  dwc := fun _ ↦ continuous_const
  vc := continuous_const
  sphere := by
    intro s _
    simp [apply_ite norm, ite_pow, Real.norm_eq_abs, sq_abs]
  twist := by
    intro j
    by_cases h : j = G.top
    · subst j
      simp [turn_spec]
    · simp [h]
  fixed := by simp
  winding := by simp

lemma helix_h (k : ℤ) (hk : k ≠ 0) (s : ℝ) :
    (helix G k hk).h s = (turn G k)^2 * G.R^2 := by
  simp [Lift.h, helix, apply_ite norm, ite_pow,
    Real.norm_eq_abs, mul_pow, sq_abs]

lemma helix_u (k : ℤ) (hk : k ≠ 0) (s : ℝ) : (helix G k hk).u s = G.U := by
  simp [Lift.u, helix, apply_ite norm, ite_pow, Real.norm_eq_abs, sq_abs,
    Model.U, mul_comm]

theorem helix_energy (k : ℤ) (hk : k ≠ 0) :
    (helix G k hk).E = (turn G k)^2 * G.R^2 + (k : ℝ)^2 / (1 + G.U) := by
  unfold Lift.E Lift.H Lift.V Lift.vert
  simp_rw [helix_h, helix_u]
  simp [helix]

theorem stable_formula : stable G = 1 / √(1 + G.U) := by
  have hb : BddBelow (range fun c : Lift G ↦ c.E / (c.k : ℝ)^2) :=
    ⟨1 / (1 + G.U), by rintro _ ⟨c, rfl⟩; exact normalized_lower G c⟩
  have he : (⨅ c : Lift G, c.E / (c.k : ℝ)^2) = 1 / (1 + G.U) := by
    refine le_antisymm ?_ (le_ciInf (normalized_lower G))
    have ht : Tendsto (fun n : ℕ ↦ π^2 * G.R^2 / (n : ℝ)^2 + 1 / (1 + G.U))
        atTop (𝓝 (1 / (1 + G.U))) := by
      simpa using ((tendsto_const_nhds (x := π^2 * G.R^2)).div_atTop
        ((tendsto_pow_atTop (n := 2) (by decide)).comp
          (tendsto_natCast_atTop_atTop (R := ℝ)))).add_const (1 / (1 + G.U))
    refine ge_of_tendsto ht ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hk : (n : ℤ) ≠ 0 := by omega
    refine le_trans (ciInf_le hb (helix G n hk)) ?_
    rw [helix_energy, show (helix G n hk).k = n from rfl, Int.cast_natCast, add_div,
      div_right_comm ((n : ℝ)^2), div_self (by positivity)]
    have ha : (turn G n)^2 ≤ π^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_arg_le_pi _) _
    gcongr
  rw [stable, he, Real.sqrt_div zero_le_one, Real.sqrt_one]

theorem gap_limit (θ : ℝ) :
    Tendsto (fun r : ℝ ↦ 1 - 1 / √(1 + r^2 * θ^2)) (𝓝[>] 0) (𝓝 0) := by
  have ht : Continuous (fun r : ℝ ↦ 1 - 1 / √(1 + r^2 * θ^2)) := by
    fun_prop (disch := intro r; positivity)
  simpa using ht.continuousAt (x := 0) |>.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))

end Katz
