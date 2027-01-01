import Hull
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open MeasureTheory Set Filter
namespace Compression
theorem ray {m : ℕ} {K : Set (E m)} (hk : IsCompact K) (hn : K.Nonempty)
    {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {b : α → ℝ} (hb : Measurable b) (hi : Integrable b ν) (hp : ∀ x, 0 ≤ b x)
    {f : α → E m} (hf : Measurable f) (hK : ∀ x, f x ∈ K) :
    ∃ y ∈ convexHull ℝ K, (∫ x, b x • f x ∂ν) = (∫ x, b x ∂ν) • y := by
  let μ := ν.withDensity (fun x => ENNReal.ofReal (b x))
  letI : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  have eq : (∫ x, f x ∂μ) = ∫ x, b x • f x ∂ν := by
    simpa [hp] using
      (integral_withDensity_eq_integral_toReal_smul (μ := ν) hb.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f)
  have mass : μ.real univ = ∫ x, b x ∂ν := by
    have e := integral_withDensity_eq_integral_toReal_smul (μ := ν) hb.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun _ => (1:ℝ))
    simpa [μ, integral_const, hp] using e
  rw [← eq, ← mass]
  by_cases h : μ = 0
  · obtain ⟨z,hz⟩ := hn
    exact ⟨z,subset_convexHull ℝ K hz, by simp [h]⟩
  letI : NeZero μ := ⟨h⟩
  obtain ⟨C,hC⟩ := hk.isBounded.exists_norm_le
  have hfi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun x => hC _ (hK x))
  exact ⟨_, (convex_convexHull ℝ K).average_mem (compact_hull hk hn).isClosed
    (Eventually.of_forall fun x => subset_convexHull ℝ K (hK x)) hfi,
    (measure_smul_average (μ := μ) f).symm⟩
end Compression
