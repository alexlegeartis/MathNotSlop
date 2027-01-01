import MomentCompare
open MeasureTheory
namespace MS
theorem integrate_polar {X : Type*} [MeasurableSpace X] (σ : Measure X)
    [IsProbabilityMeasure σ] {n : ℕ} (C : PolarSeries n)
    (f : X → ℝ) (hf : Measurable f) (lo : ∀ x, 0 ≤ f x) (hi : ∀ x, f x ≤ 1) :
    (∫ x, (1/((n:ℝ)-f x))^n ∂σ) =
        ∑' k, C.c k * ∫ x, f x ^ k ∂σ := by
  have eq : (fun x => (1/((n:ℝ)-f x))^n) =
      fun x => ∑' k, C.c k * f x ^ k := funext fun x => C.formula _ (lo x) (hi x)
  rw [eq]
  have dom (k : ℕ) (x : X) : ‖C.c k * f x ^ k‖ ≤ C.c k := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (C.pos k).le (pow_nonneg (lo x) k))]
    exact mul_le_of_le_one_right (C.pos k).le (pow_le_one₀ (lo x) (hi x))
  have hi' (k : ℕ) : Integrable (fun x => C.c k * f x ^ k) σ :=
    (integrable_const (C.c k)).mono' (by fun_prop) (Filter.Eventually.of_forall (dom k))
  have hs : Summable (fun k => ∫ x, ‖C.c k * f x ^ k‖ ∂σ) := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun x => norm_nonneg _) ?_ C.summable
    intro k
    simpa using integral_mono (hi' k).norm (integrable_const (C.c k)) (dom k)
  rw [← integral_tsum_of_summable_integral_norm (F := fun k x => C.c k * f x ^ k) hi' hs]
  simp_rw [integral_const_mul]
end MS
