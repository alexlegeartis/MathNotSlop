import BarrierFactorial
import Mathlib.Analysis.SpecialFunctions.Exp
open scoped BigOperators
namespace OSP.Erdos413

theorem absent_prod_exp (P : Finset ℕ) (v : ℕ → ℝ)
    (hv : ∀ i ∈ P, v i ≤ 1) :
    (∏ i ∈ P, (1-v i)) ≤ Real.exp (-(∑ i ∈ P, v i)) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro j hj
    exact sub_nonneg.mpr (hv j hj)
  · intro j hj
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-v j)

theorem truncated_exp_tail (P : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ i ∈ P, w i ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    symTrunc P w (2*k) ≤ Real.exp (-(∑ i ∈ P, w i)) +
      (∑ i ∈ P, w i) ^ (2*k+1) / (Nat.factorial (2*k+1) : ℝ) := by
  have ha := absent_prod_exp P w (fun i hi => (hw i hi).2)
  have he := factorial_esym_le_pow P w (fun i hi => (hw i hi).1) (2*k+1)
  have hh : (0:ℝ) < (Nat.factorial (2*k+1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have he' : (∑ t ∈ P.powersetCard (2*k+1), ∏ p ∈ t, w p) ≤
      (∑ i ∈ P, w i) ^ (2*k+1) / (Nat.factorial (2*k+1) : ℝ) := by
    apply (le_div_iff₀ hh).mpr
    rw [mul_comm]
    exact he
  have ht := (sub_le_iff_le_add).mp (symmetric_weighted_tail P w hw k).2
  rw [add_comm] at ht
  exact ht.trans (add_le_add ha he')

#print axioms truncated_exp_tail
end OSP.Erdos413
