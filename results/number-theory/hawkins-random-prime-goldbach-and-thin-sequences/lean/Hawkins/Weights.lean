import Hawkins.Growth

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology
namespace Hawkins

open Asymptotics
open Real (log)

/-- Prefix sums, with indices starting at zero. -/
def total (w : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, w i

lemma total_step (w : ℕ → ℝ) (n : ℕ) : total w (n+1) = total w n + w n := sum_range_succ _ _

lemma weighted_limit {w u : ℕ → ℝ} {l : ℝ} (hw : ∀ n, 0 ≤ w n)
    (hW : Tendsto (total w) atTop atTop) (hu : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n => total (fun i => u i * w i) n / total w n) atTop (𝓝 l) := by
  have ho : (fun i => (u i - l) * w i) =o[atTop] w := by
    simpa using ((isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hu)).mul_isBigO
      (isBigO_refl w atTop)
  have h := ((ho.sum_range hw hW).tendsto_div_nhds_zero).add_const l
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hW.eventually_ne_atTop 0] with n hn
  simp only [total, sub_mul, sum_sub_distrib, ← mul_sum] at *
  field_simp
  ring

lemma total_pos {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (n : ℕ) : 0 < 1 + total w n :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => hw i)

lemma telescoping {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) :
    Summable (fun i => w i / (1 + total w (i+1))^2) := by
  refine summable_of_sum_range_le (c := 1) (fun i => div_nonneg (hw i) (sq_nonneg _)) ?_
  intro n
  calc
    _ ≤ ∑ i ∈ range n, ((1 + total w i)⁻¹ - (1 + total w (i+1))⁻¹) := by
      refine sum_le_sum fun i _ => ?_
      have hp := total_pos hw i
      have hp' := total_pos hw (i+1)
      field_simp
      rw [total_step]
      nlinarith [sq_nonneg (w i)]
    _ ≤ 1 := by
      rw [sum_range_sub' (fun i => (1 + total w i)⁻¹)]
      have hp := inv_pos.mpr (total_pos hw n)
      simp only [show total w 0 = 0 by simp [total], add_zero, inv_one]
      linarith

lemma series_parts {w v y : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (h₀ : y 0 = 0)
    (hy : ∀ i, y (i+1) = y i + w i / (1 + total w (i+1)) * v i) (n : ℕ) :
    total (fun i => w i * v i) n =
      (1 + total w n)*y n - total (fun i => y i * w i) n := by
  induction n with
  | zero => simp [total, h₀]
  | succ n ih =>
    rw [total_step, ih, total_step (fun i => y i * w i), hy, mul_add,
      show (1 + total w (n+1)) * (w n / (1 + total w (n+1)) * v n) = w n * v n by
        have := total_pos hw (n+1); field_simp, total_step]
    ring

/-- Kronecker's lemma in the form needed here. -/
lemma kronecker {w v y : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (hW : Tendsto (total w) atTop atTop)
    (h₀ : y 0 = 0) (hy : ∀ i, y (i+1) = y i + w i / (1 + total w (i+1)) * v i)
    {l : ℝ} (hl : Tendsto y atTop (𝓝 l)) :
    Tendsto (fun n => total (fun i => w i * v i) n / total w n) atTop (𝓝 0) := by
  have h := (((hW.const_div_atTop 1).add_const 1).mul hl).sub (weighted_limit hw hW hl)
  rw [zero_add, one_mul, sub_self] at h
  refine h.congr' ?_
  filter_upwards [hW.eventually_ne_atTop 0] with n hn
  rw [series_parts hw h₀ hy]
  field_simp

lemma variance_thin {t : ℕ → ℕ} (ht : StrictMono t) {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hl : Tendsto (fun n => w n * log (t n)) atTop (𝓝 1)) :
    Summable (fun i => (w i / (1 + total w (i+1)))^2 * (harmonic (t i) : ℝ)) := by
  have h : Tendsto (fun i => w i * (harmonic (t i) : ℝ)) atTop (𝓝 1) := by
    have hh := hl.mul (harmonic_ratio.comp ht.tendsto_atTop)
    rw [one_mul] at hh
    refine hh.congr' ?_
    filter_upwards [(log_top.comp ht.tendsto_atTop).eventually_ne_atTop 0] with i hi
    simp only [Function.comp_apply] at *
    field_simp
  apply ((telescoping hw).mul_left 2).of_norm_bounded_eventually_nat
  filter_upwards [h.eventually_lt_const (show (1:ℝ) < 2 by norm_num)] with i hi
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (harmonic_nonneg _)), div_pow,
    div_mul_eq_mul_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left hi.le (hw i)]

lemma weighted_mertens {t : ℕ → ℕ} (ht : StrictMono t) {w : ℕ → ℝ}
    (hl : Tendsto (fun n => w n * log (t n)) atTop (𝓝 1)) :
    ∀ᵐ ω ∂law, Tendsto (fun i => w i * M (t i) ω) atTop (𝓝 1) := by
  filter_upwards [mertens] with ω hm
  have hh := hl.mul (hm.comp ht.tendsto_atTop)
  rw [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [(log_top.comp ht.tendsto_atTop).eventually_ne_atTop 0] with i hi
  simp only [Function.comp_apply] at *
  field_simp

end Hawkins
