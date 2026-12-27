import Hawkins.Growth

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology
namespace Hawkins

open Real (log)

/-- A predictable coefficient with increments bounded in absolute value by one. -/
structure Admissible (a : ℕ → Ω → ℝ) : Prop where
  known : ∀ n, Known n (a n)
  bound : ∀ n ω, (a n ω * Z n ω)^2 ≤ 1

def noise (a : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ range n, a i ω * Z i ω

variable {a : ℕ → Ω → ℝ}

lemma noise_step (n : ℕ) (ω : Ω) :
    noise a (n+1) ω = noise a n ω + a n ω * Z n ω := sum_range_succ _ _

lemma Admissible.noise_known (ha : Admissible a) (n : ℕ) : Known n (noise a n) := by
  induction n with
  | zero => simpa [noise] using known_const 0 0
  | succ n ih =>
    simp_rw [show noise a (n+1) = fun ω => noise a n ω + a n ω * Z n ω from funext (noise_step n)]
    exact (ih.mono n.le_succ).add (((ha.known n).mono n.le_succ).mul (Z_known n))

lemma Admissible.second (ha : Admissible a) (n : ℕ) :
    (∫ ω, noise a n ω ^ 2 ∂law) ≤ n := by
  induction n with
  | zero => simp [noise]
  | succ n ih =>
    simp_rw [noise_step]
    rw [second_step (ha.noise_known n) (ha.known n), Nat.cast_succ]
    refine add_le_add ih ?_
    have hi := ((((ha.known n).mono n.le_succ).mul (Z_known n)).pow 2).int
    simpa using integral_mono hi (integrable_const (1:ℝ)) (ha.bound n)

lemma fourth_bound (x y : ℝ) (hy : y^2 ≤ 1) :
    (x+y)^4 ≤ x^4 + 8*x^2 + 3 + 4*x^3*y := by
  nlinarith [sq_nonneg (x*y-y^2), mul_le_mul_of_nonneg_left hy (sq_nonneg x),
    mul_le_mul_of_nonneg_left hy (sq_nonneg y)]

/-- The fourth moment suffices to sum over all target integers. -/
lemma Admissible.fourth (ha : Admissible a) (n : ℕ) :
    (∫ ω, noise a n ω ^ 4 ∂law) ≤ 4 * (n : ℝ)^2 := by
  induction n with
  | zero => simp [noise]
  | succ n ih =>
    have hx := ha.noise_known n
    have h₂ := (known_const n 8).mul (hx.pow 2)
    have h₄ := (hx.pow 4).add h₂
    have h₅ := h₄.add (known_const n 3)
    have h₆ := ((known_const n 4).mul (hx.pow 3)).mul (ha.known n)
    have h₇ := (h₆.mono n.le_succ).mul (Z_known n)
    have hle := integral_mono ((ha.noise_known (n+1)).pow 4).int
      ((h₅.mono n.le_succ).add h₇).int (by
        intro ω
        dsimp only
        rw [noise_step, mul_assoc (4 * noise a n ω ^ 3)]
        exact fourth_bound _ _ (ha.bound n ω))
    rw [integral_add h₅.int h₇.int, orthogonal h₆, integral_add h₄.int (integrable_const _),
      integral_add (hx.pow 4).int h₂.int, integral_const_mul, integral_const,
      probReal_univ, one_smul] at hle
    rw [Nat.cast_succ]
    linarith [ha.second n]

lemma ae_zero_of_summable {f : ℕ → Ω → ℝ} (hi : ∀ n, Integrable (f n) law)
    (hs : Summable (fun n => ∫ ω, ‖f n ω‖ ∂law)) :
    ∀ᵐ ω ∂law, Tendsto (fun n => f n ω) atTop (𝓝 0) := by
  have hm (n : ℕ) : AEMeasurable (fun ω => ‖f n ω‖ₑ) law := (hi n).1.enorm
  have hn : ∫⁻ ω, ∑' n, ‖f n ω‖ₑ ∂law ≠ ∞ := by
    rw [lintegral_tsum hm]
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hi _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (fun _ => norm_nonneg _)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) hn] with ω h
  apply Summable.tendsto_atTop_zero
  apply Summable.of_norm
  simpa using ENNReal.summable_toReal h.ne

/-- No independence between the different targets n is required. -/
theorem deviation (a : ℕ → ℕ → Ω → ℝ) (ha : ∀ n, Admissible (a n)) (k : ℕ) :
    ∀ᵐ ω ∂law, Tendsto (fun n => noise (a n) n ω * log n ^ k / (n : ℝ)) atTop (𝓝 0) := by
  let f (n : ℕ) (ω : Ω) := noise (a n) n ω * log n ^ k / (n : ℝ)
  have hi (n : ℕ) : Integrable (fun ω => f n ω ^ 4) law :=
    by
      have hf : Known n (f n) := by
        intro ω η h
        unfold f
        rw [((ha n).noise_known n) h]
      exact (hf.pow 4).int
  have hs : Summable (fun n => ∫ ω, ‖f n ω ^ 4‖ ∂law) := by
    apply ((log_sum (k*4)).mul_left 4).of_norm_bounded_eventually_nat
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h0 : (0:ℝ) < n := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hnorm (x : ℝ) : ‖x^4‖ = x^4 := Real.norm_of_nonneg (by positivity)
    simp only [hnorm]
    simp only [f, div_pow, mul_pow, integral_div, integral_mul_const, pow_mul]
    have h := mul_le_mul_of_nonneg_right ((ha n).fourth n)
      (show 0 ≤ (log n ^ k)^4 by positivity)
    calc
      _ ≤ (4 * (n:ℝ)^2 * (log n ^ k)^4) / (n:ℝ)^4 := div_le_div_of_nonneg_right h (by positivity)
      _ = 4 * ((log n ^ k) ^ 4 / (n : ℝ) ^ 2) := by field_simp
  filter_upwards [ae_zero_of_summable hi hs] with ω h
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have H := h.sqrt.sqrt
  simpa only [Function.comp_def, show 4 = 2*2 from rfl, pow_mul, Real.sqrt_sq_eq_abs,
    show ∀ x : ℝ, |x^2| = x^2 from fun x => abs_of_nonneg (sq_nonneg x), Real.sqrt_zero, f] using H

/-- Applied to a predictable weight in [0,1], this gives a bounded difference. -/
lemma admissible_div (w : ℕ → Ω → ℝ) (hw : ∀ n, Known n (w n))
    (h₀ : ∀ n ω, 0 ≤ w n ω) (h₁ : ∀ n ω, w n ω ≤ 1) :
    Admissible (fun n ω => w n ω * (M n ω)⁻¹) := by
  refine ⟨fun n => (hw n).mul (M_known n).inv, fun n ω => ?_⟩
  have hp := M_pos n ω
  have hi : (M n ω)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (M_ge n ω)
  have he : w n ω * (M n ω)⁻¹ * Z n ω = w n ω * (X n ω - (M n ω)⁻¹) := by
    unfold Z; field_simp
  rw [he, ← sq_abs, abs_mul, abs_of_nonneg (h₀ n ω)]
  have hb : |X n ω - (M n ω)⁻¹| ≤ 1 := abs_le.mpr
    ⟨by linarith [X_nonneg n ω], by linarith [X_le n ω, inv_pos.mpr hp]⟩
  exact pow_le_one₀ (mul_nonneg (h₀ n ω) (abs_nonneg _))
    (mul_le_one₀ (h₁ n ω) (abs_nonneg _) hb)

end Hawkins
