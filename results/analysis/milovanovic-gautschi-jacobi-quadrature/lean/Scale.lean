import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory Set
namespace StieltjesScale

theorem scale (p a : ℝ) (ha : 0 < a) :
    (∫ s : ℝ in Ioi 0, s ^ p / (s + a)) =
    a ^ p * ∫ r : ℝ in Ioi 0, r ^ p / (r + 1) := by
  have hh := integral_comp_mul_left_Ioi' (fun s : ℝ => s ^ p / (s + a)) 0 ha
  rw [mul_zero] at hh
  rw [← hh, smul_eq_mul, ← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have h : 0 < r := hr
  change a * ((a * r) ^ p / (a * r + a)) = a ^ p * (r ^ p / (r + 1))
  rw [Real.mul_rpow ha.le h.le]
  field_simp
  <;> ring

theorem transfer (p a : ℝ) (ha : 0 < a)
    (hc : 0 < ∫ r : ℝ in Ioi 0, r ^ p / (r + 1)) :
    IntegrableOn (fun s : ℝ => s ^ p / (s + a)) (Ioi 0) ∧
    a ^ p = (∫ s : ℝ in Ioi 0, s ^ p / (s + a)) /
      (∫ r : ℝ in Ioi 0, r ^ p / (r + 1)) := by
  constructor
  · by_contra hn
    have hz : (∫ s : ℝ in Ioi 0, s ^ p / (s + a)) = 0 := integral_undef hn
    rw [scale p a ha] at hz
    exact (mul_pos (Real.rpow_pos_of_pos ha p) hc).ne' hz
  · rw [scale p a ha, mul_div_cancel_right₀ _ hc.ne']
end StieltjesScale
