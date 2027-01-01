import Scale
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open MeasureTheory Set intervalIntegral
namespace StieltjesScale

theorem norm_pos {p : ℝ} (hl : -1 < p) (hu : p < 0) :
    0 < ∫ s : ℝ in Ioi 0, s ^ p / (s + 1) := by
  let f : ℝ → ℝ := fun s => s ^ p / (s + 1)
  have hm : Measurable f := by unfold f; fun_prop
  have hp : ∀ s : ℝ, 0 < s → 0 < f s := by
    intro s hs
    unfold f
    positivity
  have hi : IntegrableOn f (Ioi 0) := by
    rw [← Ioo_union_Ici_eq_Ioi (show (0:ℝ) < 1 by norm_num)]
    apply IntegrableOn.union
    · have h0 := (integrableOn_Ioo_rpow_iff (show (0:ℝ) < 1 by norm_num)).2 hl
      apply h0.integrable.mono hm.aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ := volume)
        (show MeasurableSet (Ioo (0:ℝ) 1) from measurableSet_Ioo)] with s hs
      have hs0 : 0 < s := hs.1
      rw [Real.norm_of_nonneg (hp s hs0).le,
        Real.norm_of_nonneg (Real.rpow_pos_of_pos hs0 p).le]
      exact div_le_self (Real.rpow_pos_of_pos hs0 p).le (by linarith : 1 ≤ s+1)
    · rw [integrableOn_Ici_iff_integrableOn_Ioi]
      have h1 := integrableOn_Ioi_rpow_of_lt (show p-1 < -1 by linarith)
        (show (0:ℝ) < 1 by norm_num)
      apply h1.integrable.mono hm.aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ := volume)
        (show MeasurableSet (Ioi (1:ℝ)) from measurableSet_Ioi)] with s hs
      have hs0 : 0 < s := lt_trans zero_lt_one hs
      rw [Real.norm_of_nonneg (hp s hs0).le,
        Real.norm_of_nonneg (Real.rpow_pos_of_pos hs0 (p-1)).le,
        Real.rpow_sub_one hs0.ne']
      exact div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hs0 p).le hs0 (by linarith)
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hp s hs).le
  apply (integral_pos_iff_support_of_nonneg_ae hn hi.integrable).2
  have sub : Ioi (0 : ℝ) ⊆ Function.support f := fun s hs => (hp s hs).ne'
  apply lt_of_lt_of_le _ (measure_mono sub)
  simp [Measure.restrict_apply, measurableSet_Ioi]
end StieltjesScale
