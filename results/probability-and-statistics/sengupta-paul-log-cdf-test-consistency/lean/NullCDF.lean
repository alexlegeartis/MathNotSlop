import Null
import Quantile
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open MeasureTheory ProbabilityTheory Set Real
namespace SP
lemma cdf_nullLaw {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    cdf (nullLaw p) x = if x < 0 then 0 else if x < 1 then p ^ (1-x) else 1 := by
  rw [cdf_eq_real,Measure.real,nullLaw,Measure.map_apply (nullQ_meas p) measurableSet_Iic]
  by_cases hx : x < 0
  · have h : nullQ p ⁻¹' Iic x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro u hu
      exact hx.not_ge ((le_max_left _ _).trans (show nullQ p u ≤ x from hu))
    simp [hx,h]
  rw [if_neg hx]
  have hl := log_neg hp.1 hp.2
  have h0 := le_of_not_gt hx
  by_cases h1 : x < 1
  · rw [if_pos h1]
    have hpos : 0 < p ^ (1-x) := Real.rpow_pos_of_pos hp.1 _
    have hh : p ^ (1-x) ∈ Icc (0:ℝ) 1 :=
      ⟨hpos.le,Real.rpow_le_one hp.1.le hp.2.le (sub_nonneg.mpr h1.le)⟩
    have heq : nullQ p ⁻¹' Iic x =ᵐ[U] Iic (p ^ (1-x)) := by
      filter_upwards [U_ae] with u hu
      apply propext
      change max 0 (1-log u/log p) ≤ x ↔ u ≤ p ^ (1-x)
      rw [max_le_iff,and_iff_right h0,← Real.log_le_log_iff hu.1 hpos,Real.log_rpow hp.1,
        sub_le_comm, le_div_iff_of_neg hl]
    rw [measure_congr heq,U_Iic hh,ENNReal.toReal_ofReal hpos.le]
  · rw [if_neg h1]
    have heq : nullQ p ⁻¹' Iic x =ᵐ[U] univ := by
      filter_upwards [U_ae] with u hu
      apply propext
      change max 0 (1-log u/log p) ≤ x ↔ u ∈ univ
      have h := div_nonneg_of_nonpos (log_neg hu.1 hu.2).le hl.le
      exact iff_of_true (max_le h0 (by linarith)) (mem_univ u)
    rw [measure_congr heq,measure_univ,ENNReal.toReal_one]
end SP
