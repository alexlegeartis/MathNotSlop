import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic
open scoped BigOperators
namespace BandHolder
lemma cubeSum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {N : ℝ} (h : ∑ i ∈ s, w i ≤ N) :
    ∑ i ∈ s, (w i) ^ (1 / 3 : ℝ) ≤
      (s.card : ℝ) ^ (2 / 3 : ℝ) * N ^ (1 / 3 : ℝ) := by
  have hp : Real.HolderConjugate 3 (3 / 2) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have H := Real.inner_le_Lp_mul_Lq_of_nonneg s
    (f:=fun i => (w i) ^ (1 / 3 : ℝ)) (g:=fun _ => (1 : ℝ)) hp
    (fun i hi => Real.rpow_nonneg (hw i hi) _) (fun _ _ => zero_le_one)
  have he : (∑ i ∈ s, ((w i) ^ (1 / 3 : ℝ)) ^ (3 : ℝ)) = ∑ i ∈ s, w i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Real.rpow_mul (hw i hi)]
    norm_num
  simp only [mul_one,he,Real.one_rpow,Finset.sum_const,nsmul_eq_mul,
    show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num] at H
  rw [mul_comm]
  exact H.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (Finset.sum_nonneg hw) h (by norm_num)) (by positivity))
end BandHolder
