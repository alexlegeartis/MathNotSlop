import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
open MeasureTheory Set Real
namespace AtomBound
lemma estimate {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hi : Integrable f μ) (r s : ℝ) (hu : ∀ t, f t ≤ log 2)
    (hs : f s = log (1-r)) :
    ∫ t, f t ∂μ ≤ (μ {s}).toReal * log (1-r) + (1-(μ {s}).toReal)*log 2 := by
  let c := log (1-r) - log 2
  have hm := measurableSet_singleton s
  have hi' : Integrable (({s} : Set ℝ).indicator (fun _ => c)) μ := by
    exact (integrable_const c).indicator hm
  have h := integral_mono hi (hi'.add (integrable_const (log 2))) (by
    intro x
    simp only [Pi.add_apply]
    by_cases hx : x = s
    · subst x; simp [hs,c]
    · simpa [hx] using hu x)
  simp only [Pi.add_apply] at h
  rw [integral_add hi' (integrable_const _), integral_indicator_const c hm,
    integral_const] at h
  simp [Measure.real,smul_eq_mul,c] at h
  linarith
end AtomBound
