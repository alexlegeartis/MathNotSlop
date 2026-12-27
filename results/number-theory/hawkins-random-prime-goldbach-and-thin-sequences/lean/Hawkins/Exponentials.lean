import Hawkins.Polynomials

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology
namespace Hawkins

open Real (log)

/-- Positive exponents in order. Values below two can never count. -/
def exponential (a b : ℤ) (n : ℕ) : ℕ := (a^(n+1) + b).toNat

lemma exponential_growth (a b : ℤ) (ha : 2 ≤ a) :
    Growing (exponential a b) ∧
    Tendsto (fun n => log (exponential a b n) / n) atTop (𝓝 (log (a : ℝ))) := by
  have h₁ : (1:ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have h₀ := zero_lt_one.trans h₁
  have hp : Tendsto (fun n : ℕ => (a:ℝ)^(n+1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt h₁).comp (tendsto_add_atTop_nat 1)
  have hg : Tendsto (fun n : ℕ => (a:ℝ)^(n+1) + b) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hp
  have hm : ∀ᶠ i : ℕ in atTop, (a:ℝ)^(i+1) + b < (a:ℝ)^(i+1+1) + b :=
    Eventually.of_forall fun i => add_lt_add_left (pow_lt_pow_right₀ h₁ (Nat.lt_succ_self _)) _
  obtain ⟨hg',he⟩ := integer_tail (u := fun n => a^(n+1) + b) (fun i => by push_cast; rfl) hg hm
  refine ⟨hg', ?_⟩
  have hratio : Tendsto (fun i => (exponential a b i : ℝ) / (a:ℝ)^(i+1))
      atTop (𝓝 1) := by
    have H := (hp.const_div_atTop b).const_add 1
    rw [add_zero] at H
    refine H.congr' ?_
    filter_upwards [he] with n hn
    unfold exponential
    rw [hn, add_div, div_self (by positivity)]
  have hs := (hratio.log one_ne_zero).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := hs.add ((shift_ratio 1).mul_const (log (a:ℝ)))
  rw [one_mul, zero_add] at h
  refine h.congr' ?_
  filter_upwards [hratio.eventually_ne one_ne_zero] with i hi
  have he' : (exponential a b i : ℝ) ≠ 0 := fun he' => hi (by rw [he', zero_div])
  rw [Real.log_div he' (by positivity), Real.log_pow]
  ring

theorem exponential_count (a b : ℤ) (ha : 2 ≤ a) : ∀ᵐ ω ∂law,
    Tendsto (fun n => count (exponential a b) ω n / (log n / log (a:ℝ))) atTop (𝓝 1) := by
  obtain ⟨hg,hl⟩ := exponential_growth a b ha
  exact exponential_count_of_log hg (Real.log_pos (by exact_mod_cast (show 1 < a by omega))) hl

end Hawkins
