import Measures

noncomputable section
open Set Function MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal Classical
namespace BCD

theorem fold_pos_nonneg (b x : C) : 0 ≤ s b (Fpos b x) := by
  by_cases h : x ∈ Hpos b
  · have h' : 0 < s b x := h
    simpa [Fpos,Set.piecewise,h] using h'.le
  · have h' : s b x ≤ 0 := not_lt.mp h
    rw [Fpos,Set.piecewise_eq_of_notMem _ _ _ h,s_R]
    exact neg_nonneg.mpr h'

theorem fold_neg_nonpos (b x : C) : s b (Fneg b x) ≤ 0 := by
  by_cases h : x ∈ Hneg b
  · have h' : s b x < 0 := h
    simpa [Fneg,Set.piecewise,h] using h'.le
  · have h' : 0 ≤ s b x := not_lt.mp h
    rw [Fneg,Set.piecewise_eq_of_notMem _ _ _ h,s_R]
    exact neg_nonpos.mpr h'

theorem neg_restrict_pos (b : C) (μ : Measure C) :
    (μ.map (Fneg b)).restrict (Hpos b) = 0 := by
  have h : Fneg b ⁻¹' Hpos b = ∅ := by
    ext x; simp only [mem_preimage,mem_empty_iff_false,iff_false]
    exact not_lt_of_ge (fold_neg_nonpos b x)
  rw [← measure_univ_eq_zero,Measure.restrict_apply_univ,Measure.map_apply (fn_meas b) (hp_meas b),h,measure_empty]

theorem pos_restrict_neg (b : C) (μ : Measure C) :
    (μ.map (Fpos b)).restrict (Hneg b) = 0 := by
  have h : Fpos b ⁻¹' Hneg b = ∅ := by
    ext x; simp only [mem_preimage,mem_empty_iff_false,iff_false]
    exact not_lt_of_ge (fold_pos_nonneg b x)
  rw [← measure_univ_eq_zero,Measure.restrict_apply_univ,Measure.map_apply (fp_meas b) (hn_meas b),h,measure_empty]

theorem stationary_pos (b : C) (p q : ℝ≥0) (μ : Measure C) (h : P b p q μ = μ) :
    μ.restrict (Hpos b) = p • ((μ+μ.map (R b)).restrict (Hpos b)) := by
  have e := congrArg (fun m : Measure C => m.restrict (Hpos b)) (map_fold_sum b μ)
  simp [Measure.restrict_add,neg_restrict_pos] at e
  nth_rw 1 [← h]
  simp [P,Measure.restrict_add,Measure.restrict_smul,neg_restrict_pos,e]

theorem stationary_neg (b : C) (p q : ℝ≥0) (μ : Measure C) (h : P b p q μ = μ) :
    μ.restrict (Hneg b) = q • ((μ+μ.map (R b)).restrict (Hneg b)) := by
  have e := congrArg (fun m : Measure C => m.restrict (Hneg b)) (map_fold_sum b μ)
  simp [Measure.restrict_add,pos_restrict_neg] at e
  nth_rw 1 [← h]
  simp [P,Measure.restrict_add,Measure.restrict_smul,pos_restrict_neg,e]

theorem balanced_reflect (b : C) (μ : Measure C) [IsFiniteMeasure μ]
    (h : P b (1/2) (1/2) μ = μ) : μ.map (R b) = μ := by
  have h' := h
  rw [balanced] at h'
  ext A hA
  have e := congrArg (fun m : Measure C => m.real A) h'
  letI := μ.isFiniteMeasure_map (R b)
  rw [measureReal_nnreal_smul_apply,measureReal_add_apply (measure_ne_top μ A) (measure_ne_top _ A)] at e
  norm_num at e
  have ee : μ.real A = (μ.map (R b)).real A := by linarith
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ A) (measure_ne_top _ A)).mp ee.symm
end BCD
