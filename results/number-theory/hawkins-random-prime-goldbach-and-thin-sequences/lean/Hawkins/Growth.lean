import Hawkins.Moments

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology
namespace Hawkins

open Real (log)

lemma log_top : Tendsto (fun n : ℕ => log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma log_sum (k : ℕ) : Summable (fun n : ℕ => log n ^ k / (n : ℝ)^2) := by
  apply (Real.summable_one_div_nat_rpow.mpr (show (1 : ℝ) < 3/2 by norm_num)).of_norm_bounded_eventually_nat
  have h := ((isLittleO_log_rpow_rpow_atTop (k : ℝ) (show (0 : ℝ) < 1/2 by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [h, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  simp only [Function.comp_apply, Real.rpow_natCast, one_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg hn'.le _)] at hn
  rw [norm_div, Real.norm_of_nonneg (sq_nonneg _)]
  apply (div_le_div_of_nonneg_right hn (sq_nonneg (n : ℝ))).trans
  rw [← Real.rpow_two, ← Real.rpow_sub hn', one_div ((n:ℝ) ^ ((3:ℝ)/2)), ← Real.rpow_neg hn'.le]
  norm_num

lemma variance_sum : Summable (fun n : ℕ => ((n : ℝ) + 1)⁻¹ ^ 2 * (harmonic n : ℝ)) := by
  apply ((log_sum 0).add (log_sum 1)).of_norm_bounded_eventually_nat
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [inv_pow, inv_mul_eq_div, pow_zero, pow_one, ← add_div]
  rw [Real.norm_of_nonneg (div_nonneg (harmonic_nonneg n) (sq_nonneg _))]
  apply le_trans (div_le_div_of_nonneg_left (harmonic_nonneg n) (show (0:ℝ) < n^2 by positivity)
    (show (n:ℝ)^2 ≤ ((n:ℝ)+1)^2 by gcongr; linarith))
  exact div_le_div_of_nonneg_right (harmonic_le_one_add_log n) (sq_nonneg _)

lemma series_eq (n : ℕ) (ω : Ω) :
    series id (fun i => ((i : ℝ)+1)⁻¹) n ω = M n ω - 1 - (harmonic n : ℝ) := by
  induction n with
  | zero => simp [series, M, past]
  | succ n ih =>
    rw [series_step, ih, M_step, harmonic_succ]
    push_cast
    simp only [id_eq, Z]
    ring

/-- A direct proof of the reciprocal-product law at deterministic columns. -/
theorem mertens_strong : ∀ᵐ ω ∂law, ∃ c,
    Tendsto (fun n => M n ω - log n) atTop (𝓝 c) := by
  filter_upwards [series_ae strictMono_id (fun i => ((i : ℝ)+1)⁻¹) variance_sum]
    with ω h
  obtain ⟨c,hc⟩ := h
  refine ⟨_, ((hc.add Real.tendsto_harmonic_sub_log).add_const 1).congr ?_⟩
  intro n
  rw [series_eq]
  ring

lemma ratio_one {u v : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun n => u n - v n) atTop (𝓝 c)) (hv : Tendsto v atTop atTop) :
    Tendsto (fun n => u n / v n) atTop (𝓝 1) := by
  have H := (h.div_atTop hv).add_const 1
  rw [zero_add] at H
  refine H.congr' ?_
  filter_upwards [hv.eventually_ne_atTop 0] with n hn
  field_simp
  ring

theorem mertens : ∀ᵐ ω ∂law, Tendsto (fun n => M n ω / log n) atTop (𝓝 1) := by
  filter_upwards [mertens_strong] with ω h
  obtain ⟨_, hc⟩ := h
  exact ratio_one hc log_top

lemma harmonic_ratio : Tendsto (fun n => (harmonic n : ℝ) / log n) atTop (𝓝 1) :=
  ratio_one Real.tendsto_harmonic_sub_log log_top

lemma reciprocal_top {ω : Ω} (h : Tendsto (fun n => M n ω / log n) atTop (𝓝 1)) :
    Tendsto (fun n => M n ω) atTop atTop := by
  refine (h.pos_mul_atTop zero_lt_one log_top).congr' ?_
  filter_upwards [log_top.eventually_ne_atTop 0] with n hn using div_mul_cancel₀ _ hn

end Hawkins
