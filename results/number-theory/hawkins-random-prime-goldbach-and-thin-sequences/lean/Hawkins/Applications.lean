import Mathlib.Data.Finsupp.Encodable
import Hawkins.Values
import Hawkins.Exponentials

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology
namespace Hawkins

open Real (log)

lemma cut_log_ratio {t : ℕ → ℕ} (ht : Growing t) {s : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun x => s x / cut ht x) atTop (𝓝 c)) :
    Tendsto (fun x => log (s x) / log (cut ht x)) atTop (𝓝 1) := by
  apply ratio_one (c := log c) _ (log_top.comp (cut_top ht))
  refine (h.log hc.ne').congr' ?_
  filter_upwards [h.eventually_ne hc.ne', (cut_top ht).eventually_gt_atTop 0] with i hi hp
  exact Real.log_div (fun he => hi (by rw [he, zero_div])) (by positivity)

lemma power_values {t : ℕ → ℕ} (ht : Growing t) {d A : ℝ} (hd : 0 < d) (ha : 0 < A)
    (h : Tendsto (fun n => (t n : ℝ) ^ (1/d) / n) atTop (𝓝 A)) :
    ∀ᵐ ω ∂law, Tendsto (fun x => ((values t ω x).card : ℝ) /
      ((x:ℝ) ^ (1/d) / (A * log x))) atTop (𝓝 1) := by
  have hs := cut_ratio ht (s := fun x => (x:ℝ) ^ (1/d))
    (fun i j _ hij => Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hij) (by positivity)) h
  have hl := cut_log_ratio ht ha hs
  filter_upwards [polynomial_count_of_log ht hd (log_of_root hd ha h)] with ω hw
  have hv := values_limit ht (logScale_top hd) hw
  have H := ((hv.mul hl).div hs ha.ne').mul_const A
  rw [one_mul, div_mul_cancel₀ _ ha.ne'] at H
  refine H.congr' ?_
  filter_upwards [(log_top.comp (cut_top ht)).eventually_ne_atTop 0,
    (cut_top ht).eventually_gt_atTop 0, eventually_gt_atTop 0] with x hk hk' hx
  simp only [Pi.div_apply, Function.comp_apply] at *
  rw [Real.log_rpow (by positivity)]
  field_simp

theorem polynomial_values (P : Polynomial ℤ) (hd : 2 ≤ P.natDegree)
    (ha : 0 < P.leadingCoeff) :
    ∀ᵐ ω ∂law, Tendsto (fun x => ((values (polynomial P) ω x).card : ℝ) /
      ((x:ℝ) ^ (1/(P.natDegree:ℝ)) /
        ((P.leadingCoeff:ℝ) ^ (1/(P.natDegree:ℝ)) * log x))) atTop (𝓝 1) := by
  obtain ⟨hg,hr⟩ := polynomial_growth P hd ha
  exact power_values hg (Nat.cast_pos.mpr (by omega : 0 < P.natDegree)) (by positivity) hr

theorem exponential_values (a b : ℤ) (ha : 2 ≤ a) : ∀ᵐ ω ∂law,
    Tendsto (fun x => ((values (exponential a b) ω x).card : ℝ) / (log (log x) / log (a:ℝ)))
      atTop (𝓝 1) := by
  obtain ⟨ht,h⟩ := exponential_growth a b ha
  have ha' := Real.log_pos (show (1:ℝ) < a by exact_mod_cast (show 1 < a by omega))
  have hs := cut_ratio ht (s := fun x => log x)
    (fun i j hi hij => Real.log_le_log (by positivity) (Nat.cast_le.mpr hij)) h
  have hl := cut_log_ratio ht ha' hs
  filter_upwards [exponential_count a b ha] with ω hw
  have hv := values_limit ht (log_top.atTop_div_const ha') hw
  have H := hv.div hl one_ne_zero
  rw [div_one] at H
  refine H.congr' ?_
  filter_upwards [(log_top.comp (cut_top ht)).eventually_ne_atTop 0] with x hk
  simp only [Pi.div_apply, Function.comp_apply] at *
  field_simp

/-- The countable families share a single probability-one event. -/
theorem rivoal : ∀ᵐ ω ∂law,
    (∀ P : Polynomial ℤ, 2 ≤ P.natDegree → 0 < P.leadingCoeff →
      Tendsto (fun n => count (polynomial P) ω n / (n / ((P.natDegree:ℝ) * log n)))
        atTop (𝓝 1) ∧
      Tendsto (fun x => ((values (polynomial P) ω x).card : ℝ) /
        ((x:ℝ) ^ (1/(P.natDegree:ℝ)) /
          ((P.leadingCoeff:ℝ) ^ (1/(P.natDegree:ℝ)) * log x))) atTop (𝓝 1)) ∧
    (∀ a b : ℤ, 2 ≤ a →
      Tendsto (fun n => count (exponential a b) ω n / (log n / log (a:ℝ))) atTop (𝓝 1) ∧
      Tendsto (fun x => ((values (exponential a b) ω x).card : ℝ) / (log (log x) / log (a:ℝ)))
        atTop (𝓝 1)) ∧
    Tendsto (fun N : ℕ => ((pairs ω N).card : ℝ) / ((N : ℝ) / (2 * log N ^ 2)))
      atTop (𝓝 1) := by
  letI : Countable (Polynomial ℤ) :=
    @Function.Injective.countable _ (ℕ →₀ ℤ) _ _ (Polynomial.toFinsuppIso ℤ).injective
  apply Eventually.and
  · apply ae_all_iff.mpr
    intro P
    by_cases hd : 2 ≤ P.natDegree
    · by_cases ha : 0 < P.leadingCoeff
      · filter_upwards [polynomial_count P hd ha, polynomial_values P hd ha]
          with ω h₁ h₂ using fun _ _ => ⟨h₁,h₂⟩
      · exact ae_of_all _ fun _ _ hp => (ha hp).elim
    · exact ae_of_all _ fun _ hp => (hd hp).elim
  refine Eventually.and ?_ goldbach_count
  apply ae_all_iff.mpr
  intro a
  apply ae_all_iff.mpr
  intro b
  by_cases ha : 2 ≤ a
  · filter_upwards [exponential_count a b ha, exponential_values a b ha]
      with ω h₁ h₂ using fun _ => ⟨h₁,h₂⟩
  · exact ae_of_all _ fun _ hp => (ha hp).elim

end Hawkins
