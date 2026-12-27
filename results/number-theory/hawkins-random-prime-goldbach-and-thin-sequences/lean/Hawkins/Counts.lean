import Hawkins.Deviation

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology
namespace Hawkins

open Real (log)

lemma harmonic_parts (u : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, u i) * (harmonic n : ℝ) =
      (∑ i ∈ range n, u i * (harmonic i : ℝ)) +
      ∑ i ∈ range n, (((i+1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (i+1), u j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, harmonic_succ, sum_range_succ, sum_range_succ _ n, sum_range_succ _ n]
    push_cast at ih ⊢
    linear_combination ih

/-- Summation by parts with the harmonic numbers, whose increments are exact. -/
lemma log_average {u : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun n => u n * log n) atTop (𝓝 c)) :
    Tendsto (fun n => (∑ i ∈ range n, u i) * log n / (n : ℝ)) atTop (𝓝 c) := by
  have hz : Tendsto u atTop (𝓝 0) := by
    refine (h.div_atTop log_top).congr' ?_
    filter_upwards [log_top.eventually_ne_atTop 0] with n hn using mul_div_cancel_right₀ _ hn
  have hh : Tendsto (fun n => u n * (harmonic n : ℝ)) atTop (𝓝 c) := by
    have H := h.mul harmonic_ratio
    rw [mul_one] at H
    refine H.congr' ?_
    filter_upwards [log_top.eventually_ne_atTop 0] with n hn
    field_simp
  have hs := hh.cesaro.add (hz.cesaro.comp (tendsto_add_atTop_nat 1)).cesaro
  have hsum : Tendsto (fun n => (∑ i ∈ range n, u i) * (harmonic n : ℝ) / (n : ℝ))
      atTop (𝓝 c) := by
    rw [add_zero] at hs
    refine hs.congr fun n => ?_
    rw [harmonic_parts]
    simp only [Function.comp_apply]
    ring
  have H := hsum.div harmonic_ratio one_ne_zero
  rw [div_one] at H
  refine H.congr' ?_
  filter_upwards [log_top.eventually_ne_atTop 0,
    harmonic_ratio.eventually_ne one_ne_zero] with n hn hh'
  have hn' : (harmonic n : ℝ) ≠ 0 := fun he => hh' (by simp [he])
  simp only [Pi.div_apply]
  field_simp

lemma weighted_deviation (w : ℕ → ℕ → Ω → ℝ)
    (hw : ∀ n i, Known i (w n i)) (h₀ : ∀ n i ω, 0 ≤ w n i ω) (h₁ : ∀ n i ω, w n i ω ≤ 1)
    (k : ℕ) :
    ∀ᵐ ω ∂law, Tendsto (fun n =>
      ((∑ i ∈ range n, w n i ω * X i ω) - (∑ i ∈ range n, w n i ω * (M i ω)⁻¹)) *
        log n ^ k / (n : ℝ)) atTop (𝓝 0) := by
  filter_upwards [deviation _ (fun n => admissible_div (w n) (hw n) (h₀ n) (h₁ n)) k]
    with ω h
  refine h.congr fun n => ?_
  rw [← sum_sub_distrib]
  unfold noise
  congr 2
  apply sum_congr rfl
  intro i _
  have := M_pos i ω
  unfold Z
  field_simp

/-- Number of survivors in the first n candidates, i.e. the integers 2,...,n+1. -/
def hits (n : ℕ) (ω : Ω) := ∑ i ∈ range n, X i ω

theorem prime_number : ∀ᵐ ω ∂law,
    Tendsto (fun n => hits n ω * log n / (n : ℝ)) atTop (𝓝 1) := by
  have hd := weighted_deviation (fun _ _ _ => 1) (fun _ i => known_const i 1)
    (fun _ _ _ => zero_le_one) (fun _ _ _ => le_rfl) 1
  filter_upwards [hd, mertens] with ω h hm
  have hq : Tendsto (fun n => (M n ω)⁻¹ * log n) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv, mul_comm] using hm.inv₀ one_ne_zero
  have H := h.add (log_average hq)
  rw [zero_add] at H
  refine H.congr fun n => ?_
  simp only [hits, one_mul, pow_one]
  ring

end Hawkins
