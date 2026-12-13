import PositiveSieve
import ProductCount
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators
namespace ErdosMultiplicity
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

def localMomentWeight (a : ℕ) : ℕ := if a=0 then 1 else 2*a-1

theorem localMomentWeight_on_choice (c : ℕ) :
    localMomentWeight (if c=0 then 0 else c+1) = 2*c+1 := by
  by_cases h : c=0
  · simp [localMomentWeight,h]
  · simp only [localMomentWeight,if_neg h,Nat.add_one_ne_zero,if_false]
    omega

theorem sum_localMomentWeight (m : ℕ) :
    (∑ c : Fin m, localMomentWeight (if c.val=0 then 0 else c.val+1)) = m^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,localMomentWeight_on_choice]
    simp only [localMomentWeight_on_choice] at ih
    rw [ih]
    ring

noncomputable def momentWeight (n d : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, localMomentWeight (d.factorization p)

theorem momentWeight_decode {n : ℕ} (c : exponentChoices n) :
    momentWeight n (decodeExponent c) =
      ∏ p : n.primeFactors, localMomentWeight (if (c p).val=0 then 0 else (c p).val+1) := by
  unfold momentWeight
  rw [←Finset.prod_attach]
  rw [Finset.attach_eq_univ]
  apply Finset.prod_congr rfl
  intro p _
  rw [decode_factorization]
  simp only [decodeFinsupp,Finsupp.onFinset_apply,dif_pos p.2]

theorem dZero_squared_weighted_divisors (n : ℕ) (hn : 0<n) :
    dZero n ^ 2 = ∑ d : {j // j ∈ (Finset.range (n+1)).filter (fun j => Powerful j∧j∣n)},
      momentWeight n d.1 := by
  classical
  calc
    _ = ∏ p : n.primeFactors, n.factorization p.1 ^ 2 := by
      unfold dZero
      rw [←Finset.prod_pow,←Finset.prod_attach,Finset.attach_eq_univ]
    _ = ∏ p : n.primeFactors, ∑ c : Fin (n.factorization p.1),
        localMomentWeight (if c.val=0 then 0 else c.val+1) := by
      simp only [sum_localMomentWeight]
    _ = ∑ c : exponentChoices n, ∏ p : n.primeFactors,
        localMomentWeight (if (c p).val=0 then 0 else (c p).val+1) := Fintype.prod_sum _
    _ = ∑ c : exponentChoices n, momentWeight n (decodeExponent c) := by
      simp only [momentWeight_decode]
    _ = _ := by
      symm
      exact ((divisorChoicesEquiv n hn).symm.sum_comp (fun d => momentWeight n d.1)).symm

#print axioms dZero_squared_weighted_divisors
end ErdosMultiplicity
