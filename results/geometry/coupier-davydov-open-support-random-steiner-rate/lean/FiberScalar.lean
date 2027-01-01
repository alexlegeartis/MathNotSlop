import Comparison
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open MeasureTheory Set Metric
open scoped ENNReal symmDiff Interval
namespace Steiner
noncomputable section

def segment (l m : ℝ) : Set ℝ := Icc (m-l/2) (m+l/2)

lemma segment_len {l : ℝ} (hl : 0≤l) (m : ℝ) :
    volume.real (segment l m) = l := by
  rw [segment,Real.volume_real_Icc_of_le (by linarith)]
  ring

lemma segment_moment {l : ℝ} (hl : 0≤l) (m c : ℝ) :
    (∫ x in segment l m, (c+x^2) ∂volume) =
      l*c+l*m^2+l^3/12 := by
  rw [segment,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith)]
  rw [intervalIntegral.integral_add (by exact intervalIntegrable_const)
    ((continuous_pow 2).intervalIntegrable _ _),intervalIntegral.integral_const,integral_pow]
  simp only [smul_eq_mul, Nat.reduceAdd, Nat.cast_ofNat]
  ring

lemma segment_gap {l : ℝ} (hl : 0≤l) (m : ℝ) :
    volume.real (segment l m ∆ segment l (-m)) = 2*min l (2*|m|) := by
  have ha : MeasurableSet (segment l m) := measurableSet_Icc
  have hb : MeasurableSet (segment l (-m)) := measurableSet_Icc
  have ha' : volume (segment l m) ≠ ∞ := isCompact_Icc.measure_lt_top.ne
  have hb' : volume (segment l (-m)) ≠ ∞ := isCompact_Icc.measure_lt_top.ne
  have h1 := measureReal_sdiff_add_inter (μ:=volume) (s:=segment l m) hb ha'
  have h2 := measureReal_sdiff_add_inter (μ:=volume) (s:=segment l (-m)) ha hb'
  rw [segment_len hl m] at h1
  rw [segment_len hl (-m), inter_comm] at h2
  rw [measureReal_symmDiff_eq ha hb ha' hb']
  have hi : volume.real (segment l m ∩ segment l (-m)) = max (l-2*|m|) 0 := by
    unfold segment
    rw [Icc_inter_Icc,Real.volume_real_Icc]
    change max (min (m+l/2) (-m+l/2) - max (m-l/2) (-m-l/2)) 0 = _
    rcases le_total 0 m with hm|hm
    · rw [abs_of_nonneg hm,
        show max (m-l/2) (-m-l/2) = m-l/2 from max_eq_left (by linarith),
        show min (m+l/2) (-m+l/2) = -m+l/2 from min_eq_right (by linarith)]
      congr 1; ring
    · rw [abs_of_nonpos hm,
        show max (m-l/2) (-m-l/2) = -m-l/2 from max_eq_right (by linarith),
        show min (m+l/2) (-m+l/2) = m+l/2 from min_eq_left (by linarith)]
      congr 1; ring
  rw [hi] at h1 h2
  rcases le_total l (2*|m|) with h|h
  · rw [max_eq_right (by linarith)] at h1 h2
    rw [min_eq_left h]
    linarith
  · rw [max_eq_left (by linarith)] at h1 h2
    rw [min_eq_right h]
    linarith

lemma min_cube {l : ℝ} (hl : 0≤l) (m : ℝ) :
    (min l (2*|m|))^3 ≤ 4*l*m^2 := by
  rcases le_total l (2*|m|) with h|h
  · rw [min_eq_left h]
    have h2 := pow_le_pow_left₀ hl h 2
    rw [mul_pow, sq_abs] at h2
    nlinarith [mul_le_mul_of_nonneg_right h2 hl]
  · rw [min_eq_right h]
    have hh := mul_le_mul_of_nonneg_right h (sq_nonneg m)
    have he : (2*|m|)^3 = 8*|m| * m^2 := by
      calc
        (2*|m|)^3 = 8*|m| * |m| ^ 2 := by ring
        _ = _ := by rw [sq_abs]
    rw [he]
    nlinarith [hh]

theorem fiber_scalar {l : ℝ} (hl : 0≤l) (m c : ℝ) :
    0 ≤ (∫ x in segment l m, (c+x^2) ∂volume)-(∫ x in segment l 0, (c+x^2) ∂volume) ∧
    (volume.real (segment l m ∆ segment l (-m)))^3 ≤
      32*((∫ x in segment l m, (c+x^2) ∂volume)-(∫ x in segment l 0, (c+x^2) ∂volume)) := by
  rw [segment_moment hl,segment_moment hl,segment_gap hl]
  constructor
  · simp; positivity
  · have h := min_cube hl m
    nlinarith

end
end Steiner
