import AlternateModel
import Mathlib.MeasureTheory.Integral.Bochner.Set
open MeasureTheory
namespace AlternatingBound
theorem blockCS {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hz : Integrable Z μ)
    (hs : Integrable (fun w => Z w ^ 2) μ)
    (he : MeasurableSet {w | 0 < Z w}) {b : ℝ} (hb : 0 ≤ b)
    (hm : b/4 ≤ ∫ w, Z w ∂μ) (h2 : (∫ w, Z w ^ 2 ∂μ) ≤ 4) :
    b^2/64 ≤ μ.real {w | 0 < Z w} := by
  let E := {w | 0 < Z w}
  have hi : Integrable (E.indicator (fun _ => (1:ℝ))) μ :=
    (integrable_const (1:ℝ)).indicator he
  have hp := integral_mono (hz.const_mul (b/8))
    ((hs.const_mul (b^2/256)).add hi) (by
      intro w
      change b/8 * Z w ≤ b^2/256 * Z w ^ 2 + E.indicator (fun _ => (1:ℝ)) w
      by_cases hw : w ∈ E
      · rw [Set.indicator_of_mem hw]
        nlinarith [sq_nonneg (b * Z w - 16)]
      · rw [Set.indicator_of_notMem hw]
        have hn : Z w ≤ 0 := le_of_not_gt hw
        exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn).trans (by positivity))
  change (∫ x, b/8*Z x ∂μ) ≤ ∫ x, b^2/256*Z x^2+E.indicator (fun _=>1) x ∂μ at hp
  rw [integral_add (hs.const_mul (b^2/256)) hi, integral_const_mul,
      integral_const_mul, integral_indicator he, setIntegral_const, smul_eq_mul, mul_one] at hp
  change _ ≤ μ.real E
  nlinarith [mul_le_mul_of_nonneg_left hm hb, mul_le_mul_of_nonneg_left h2 (sq_nonneg b)]
end AlternatingBound
