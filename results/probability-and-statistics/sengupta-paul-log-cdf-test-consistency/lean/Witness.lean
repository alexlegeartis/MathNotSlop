import Quantile
import Ranks
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace SP
noncomputable section

def badCDF (P : Measure ℝ) : Prop :=
  ∃ a b c : ℝ, a < b ∧ b < c ∧ 0 < cdf P a ∧
    0 < (1-(b-a)/(c-a))*Real.log (cdf P a) +
      ((b-a)/(c-a))*Real.log (cdf P c) - Real.log (cdf P b)

lemma witness_levels {P : Measure ℝ} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (ha : 0 < cdf P a)
    (h : 0 < (1-(b-a)/(c-a))*Real.log (cdf P a) +
      ((b-a)/(c-a))*Real.log (cdf P c) - Real.log (cdf P b)) :
    cdf P a ≤ cdf P b ∧ cdf P b < cdf P c := by
  have H := monotone_cdf P hab.le
  have K := monotone_cdf P hbc.le
  refine ⟨H,lt_of_le_of_ne K ?_⟩
  intro E
  have H' := Real.log_le_log ha H
  have t : 0 ≤ (b-a)/(c-a) ∧ (b-a)/(c-a) ≤ 1 :=
    ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith : 0 < c-a)).2 (by linarith)⟩
  rw [← E] at h
  nlinarith [mul_nonneg (sub_nonneg.mpr t.2) (sub_nonneg.mpr H')]

lemma q_low {P : Measure ℝ} {q : ℝ→ℝ} (hq : ∀ u ∈ Ioo (0:ℝ) 1, cdf P (q u) = u)
    {u a : ℝ} (hu : u∈Ioo (0:ℝ) 1) (h : u < cdf P a) : q u < a := by
  by_contra! h'
  have H := monotone_cdf P h'
  rw [hq u hu] at H
  linarith
lemma q_high {P : Measure ℝ} {q : ℝ→ℝ} (hq : ∀ u ∈ Ioo (0:ℝ) 1, cdf P (q u) = u)
    {u a : ℝ} (hu : u∈Ioo (0:ℝ) 1) (h : cdf P a < u) : a < q u := by
  by_contra! h'
  have H := monotone_cdf P h'
  rw [hq u hu] at H
  linarith
end
end SP
