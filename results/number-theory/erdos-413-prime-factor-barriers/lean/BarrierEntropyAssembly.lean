import BarrierStirling
open scoped BigOperators
namespace OSP.Erdos413

noncomputable def lowerEntropy (u : ℝ) := u*(1-Real.log u)

theorem log_rpower_factorial_entropy {J : Type*} (P : Finset J) (n : J → ℕ)
    {R L : ℝ} (hR : 0<R) (hL : 0<L) :
    Real.log (R^(∑ i∈P,n i)/(∏ i∈P,(n i).factorial : ℝ)) =
    L*(∑ i∈P,lowerEntropy ((n i:ℝ)/L)) +
      (∑ i∈P,(n i:ℝ))*Real.log (R/L) - ∑ i∈P,logFactorialError (n i) := by
  have Hprod : 0<∏ i∈P,((n i).factorial:ℝ) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos (n i))
  rw [Real.log_div (pow_ne_zero _ hR.ne') Hprod.ne',Real.log_pow,
    Real.log_prod (fun i _ => (Nat.cast_pos.mpr (Nat.factorial_pos (n i)) : (0:ℝ)<(n i).factorial).ne')]
  push_cast
  simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hz : n i=0
  · simp [hz,lowerEntropy,logFactorialError]
  have hi' : (n i:ℝ) ≠ 0 := by exact_mod_cast hz
  simp only [lowerEntropy,logFactorialError,Real.log_div hi' hL.ne',Real.log_div hR.ne' hL.ne']
  field_simp [hL.ne']
  <;> ring

#print axioms log_rpower_factorial_entropy
end OSP.Erdos413
