import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace CMVW
lemma returns_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (y : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (y n)) (hi : ∀ n, Integrable (y n) μ)
    (hb : ∃ C : ℝ, ∀ n, (∫ ω, |y n ω| ∂μ) ≤ C) :
    ∀ᵐ ω ∂μ, ∃ C : ℝ, ∃ᶠ n in atTop, |y n ω| ≤ C := by
  obtain ⟨C,hC⟩ := hb
  have b (n : ℕ) : eLpNorm (y n) 1 μ ≤ (C.toNNReal : ℝ≥0∞) := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
    simp only [Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (hC n)
  filter_upwards [ae_bdd_liminf_atTop_of_eLpNorm_bdd one_ne_zero hm b] with ω hω
  obtain ⟨r,hr,ht⟩ := exists_between hω
  refine ⟨r.toReal,?_⟩
  have often : ∃ᶠ n in atTop, ‖y n ω‖ₑ < r :=
    frequently_lt_of_liminf_lt (h:=hr)
  exact often.mono fun n hn => by simpa using ENNReal.toReal_mono ht.ne hn.le
end CMVW
