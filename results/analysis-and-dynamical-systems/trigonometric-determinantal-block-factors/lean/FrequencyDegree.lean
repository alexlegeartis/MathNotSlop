module
public import ExpPoly
@[expose] public section
open scoped Matrix ComplexConjugate BigOperators
open Matrix Polynomial Finset Equiv
namespace TDBF

theorem signal_two_high_zero (k d : ℕ) (hd : k<d) :
    ((signal k).coeff d).coeff 2=0 := by
  classical
  rw [signal_coeff]
  apply Finset.sum_eq_zero
  intro σ hσ
  by_cases hu : σ=1
  · subst σ
    rw [coeffP_one,AddMonoidAlgebra.one_def,AddMonoidAlgebra.coeff_single]
    norm_num
  · have hs := Equiv.Perm.two_le_card_support_of_ne_one hu
    have hh : d≠2+k-σ.support.card := by omega
    simp [hh]

theorem freqPoly_two_degree (k : ℕ) : (freqPoly k 2).natDegree=k := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro d hd
    by_cases h : d<2+k+1
    · rw [freqPoly_coeff k d 2 h,signal_two_high_zero k d hd]
    · unfold freqPoly
      rw [Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro i hi
      have hh : i≠d := by have hi' := mem_range.mp hi; omega
      simp [coeff_C_mul_X_pow,hh.symm]
  · rw [freqPoly_coeff k k 2 (by omega)]
    exact signal_nonzero_frequency k

theorem affine_degree (k t : ℕ) (ht : 0<t) : (affine k t).natDegree=1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold affine
    apply (natDegree_add_le_of_le (m:=1) (n:=1) ?_ ?_).trans (by simp)
    · simp
    · exact natDegree_mul_le.trans (by simp)
  · simp [affine,show t≠0 by omega]

theorem runPoly_two_degree (k t : ℕ) (ht : 0<t) : (runPoly k t 2).natDegree=k := by
  unfold runPoly
  rw [natDegree_mul (C_ne_zero.mpr (inv_ne_zero (denom_ne k))) (by
      intro h
      have hh := comp_eq_zero_iff.mp h
      rcases hh with hh|⟨c,hc⟩
      · exact freq_two_ne_zero k hh
      · have := affine_degree k t ht
        rw [hc,natDegree_C] at this
        omega),
    natDegree_C,natDegree_comp,affine_degree k t ht,freqPoly_two_degree,zero_add,mul_one]

#print axioms TDBF.freqPoly_two_degree
#print axioms TDBF.runPoly_two_degree
end TDBF
