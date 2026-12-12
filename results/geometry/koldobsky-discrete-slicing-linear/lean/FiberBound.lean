import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set
open scoped ENNReal

namespace KoldobskySplit
def fiber {V : Type*} (S : Set (ℝ × V)) (t : ℝ) : Set V :=
  Prod.mk t ⁻¹' S

theorem product_volume_le_central_mul_interval {V : Type*} [MeasureSpace V]
    [SFinite (volume : Measure V)] (S : Set (ℝ × V)) (hS : MeasurableSet S)
    (a b : ℝ) (hslab : ∀ t, t ∉ Icc a b → fiber S t = ∅)
    (hcentral : ∀ t, volume (fiber S t) ≤ volume (fiber S 0)) :
    volume S ≤ volume (fiber S (0 : ℝ)) * ENNReal.ofReal (b - a) := by
  change (volume.prod volume) S ≤ _
  rw [Measure.prod_apply hS]
  calc
    (∫⁻ t : ℝ, volume (fiber S t)) ≤
        ∫⁻ t : ℝ, (Icc a b).indicator (fun _ => volume (fiber S 0)) t := by
      apply lintegral_mono
      intro t
      by_cases ht : t ∈ Icc a b
      · simpa [ht] using hcentral t
      · simp [ht, hslab t ht]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Icc, lintegral_const,
        Measure.restrict_apply_univ, Real.volume_Icc]

#print axioms product_volume_le_central_mul_interval
end KoldobskySplit
