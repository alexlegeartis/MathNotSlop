import Analytic
import Mathlib.Algebra.Polynomial.Eval.Degree

noncomputable section
open Filter Finset Set
open scoped BigOperators Topology
namespace DivisorMode

lemma tc_pow (i k:ℕ) : tc (fun z:ℂ=>z^i) k=if i=k then 1 else 0:=by
  unfold tc; rw [iteratedDeriv_pow]
  by_cases h:i=k
  · subst i; simp [Nat.descFactorial_self,Nat.factorial_ne_zero]
  · rw [if_neg h]
    rcases lt_or_gt_of_ne h with hlt|hlt
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    · simp [show i-k≠0 by omega]
lemma poly_eval_diff (P:Polynomial ℂ):Differentiable ℂ (fun z=>P.eval z):=by
  -- A polynomial is a finite sum of monomials.
  simp_rw [Polynomial.eval_eq_sum_range]; fun_prop
lemma poly_tc (P:Polynomial ℂ) (k:ℕ):tc (fun z=>P.eval z) k=P.coeff k:=by
  simp_rw [Polynomial.eval_eq_sum_range]
  unfold tc
  rw [iteratedDeriv_fun_sum (fun i hi=>by fun_prop),Finset.sum_div]
  simp_rw [iteratedDeriv_const_mul_field,mul_div_assoc,show ∀ i:ℕ,iteratedDeriv k (fun z:ℂ=>z^i) 0/(k.factorial:ℂ)=if i=k then 1 else 0 from fun i=>tc_pow i k]
  simp only [mul_ite,mul_one,mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · have H:P.natDegree<k:=by have HH:¬k<P.natDegree+1:=fun hh=>h (mem_range.mpr hh);omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt H]
end DivisorMode
