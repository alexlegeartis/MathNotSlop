import Scale
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open MeasureTheory Set
namespace StieltjesScale

theorem signed (μ : Measure ℝ) [SFinite μ] (F h : ℝ → ℝ) (p : ℝ)
    (hF : Measurable F) (hh : Measurable h) (ha : ∀ᵐ x ∂μ, 0 < h x)
    (hc : 0 < ∫ s : ℝ in Ioi 0, s ^ p / (s + 1))
    (hi : Integrable (fun x => F x * (h x) ^ p) μ)
    (hp : ∀ s : ℝ, 0 < s → 0 < ∫ x, F x / (s + h x) ∂μ) :
    0 < ∫ x, F x * (h x) ^ p ∂μ := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  letI : SFinite ν := by unfold ν; infer_instance
  let C := ∫ s : ℝ in Ioi 0, s ^ p / (s + 1)
  let g : ℝ → ℝ → ℝ := fun x s => F x * (s ^ p / (s + h x))
  have hg : Integrable (Function.uncurry g) (μ.prod ν) := by
    have hm : Measurable (Function.uncurry g) := by
      unfold Function.uncurry g
      fun_prop
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    constructor
    · filter_upwards [ha] with x hx
      exact ((transfer p _ hx hc).1.integrable).const_mul (F x)
    · apply (hi.norm.mul_const C).congr
      filter_upwards [ha] with x hx
      change ‖F x * h x ^ p‖ * (∫ s : ℝ in Ioi 0, s ^ p / (s + 1)) = ∫ s in Ioi (0 : ℝ), ‖g x s‖
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hx p).le, mul_assoc,
        ← scale p (h x) hx, ← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      have hs' : 0 < s := hs
      dsimp [g]
      rw [abs_mul, abs_of_nonneg (show 0 ≤ s ^ p / (s + h x) by positivity)]
  let H := fun s => ∫ x, g x s ∂μ
  have he : ∀ s : ℝ, 0 < s → 0 < H s := by
    intro s hs
    have e : H s = (∫ x, F x / (s + h x) ∂μ) * s ^ p := by
      unfold H
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with x
      dsimp [g]
      ring
    rw [e]
    exact mul_pos (hp s hs) (Real.rpow_pos_of_pos hs p)
  have hn : 0 ≤ᵐ[ν] H := by
    filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet (Ioi (0 : ℝ)) from measurableSet_Ioi)] with s hs
    exact (he s hs).le
  have hz : 0 < ∫ s, H s ∂ν := by
    apply (integral_pos_iff_support_of_nonneg_ae hn hg.integral_prod_right).2
    have sub : Ioi (0 : ℝ) ⊆ Function.support H := fun s hs => (he s hs).ne'
    apply lt_of_lt_of_le _ (measure_mono sub)
    simp [ν, Measure.restrict_apply, measurableSet_Ioi]
  have eq : (∫ x, F x * h x ^ p ∂μ) * C = ∫ s, H s ∂ν := by
    unfold H
    rw [← integral_mul_const, ← integral_integral_swap hg]
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    change F x * h x ^ p * C = ∫ s in Ioi (0 : ℝ), F x * (s ^ p / (s + h x))
    rw [integral_const_mul, scale p _ hx, mul_assoc]
    <;> rfl
  rw [← eq] at hz
  exact pos_of_mul_pos_left hz hc.le
end StieltjesScale
