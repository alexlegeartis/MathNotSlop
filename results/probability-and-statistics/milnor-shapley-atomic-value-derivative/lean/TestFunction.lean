import Distribution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace MS
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section

/-- Literal distributional derivative identity, not merely an analogy with
a CDF. Every real compactly supported C¹ test function is allowed, hence
in particular the smooth compactly supported test functions. -/
theorem distributional_identity (P : Param) (φ : ℝ→ℝ)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ x, w P x * deriv φ x) = -(∫ x, φ x ∂ μ P) := by
  let D : Set (ℝ × ℝ) := {z | z.2≤z.1}
  let f : ℝ × ℝ → ℝ := D.indicator (fun z => deriv φ z.1)
  have hD : MeasurableSet D := measurableSet_le measurable_snd measurable_fst
  have hd : Integrable (deriv φ) (volume : Measure ℝ) :=
    (hφ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv
  have hf : Integrable f (volume.prod (μ P)) := (hd.comp_fst (μ P)).indicator hD
  have ht1 (x : ℝ) : ∫ y, f (x,y) ∂ μ P = (μ P (Iic x)).toReal * deriv φ x := by
    have heq : (fun y => f (x,y)) = (Iic x).indicator (fun _=>deriv φ x) := by
      funext y
      simp [f,D,Set.indicator]
    rw [heq,integral_indicator_const _ measurableSet_Iic]
    rfl
  have ht2 (y : ℝ) : ∫ x, f (x,y) = -φ y := by
    have heq : (fun x => f (x,y)) = (Ici y).indicator (deriv φ) := by
      funext x
      simp [f,D,Set.indicator]
    rw [heq,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi]
    exact HasCompactSupport.integral_Ioi_deriv_eq hφ hc y
  calc
    (∫ x, w P x * deriv φ x) = ∫ x, (μ P (Iic x)).toReal * deriv φ x := by
      apply integral_congr_ae
      filter_upwards [value_ae_cdf P] with x hx
      rw [hx]
    _ = ∫ x, ∫ y, f (x,y) ∂ μ P := by simp_rw [ht1]
    _ = ∫ z, f z ∂ volume.prod (μ P) := (integral_prod f hf).symm
    _ = ∫ y, (∫ x, f (x,y) ∂ volume) ∂ μ P := integral_prod_symm f hf
    _ = -(∫ y, φ y ∂ μ P) := by simp_rw [ht2,integral_neg]

end
end MS
