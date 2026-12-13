import BarrierCRTProduct
import BarrierSymmetric
open scoped BigOperators
namespace OSP.Erdos413
open scoped Classical in
theorem truncated_residue_transfer {ι : Type*} (P : Finset ι) (q : ι → ℕ)
    (hq : ∀ i ∈ P, q i ≠ 0)
    (hp : Set.Pairwise (P : Set ι) (fun i j => (q i).Coprime (q j)))
    (f : ι → ℕ → ℝ) (N k : ℕ) :
    |(∑ n ∈ Finset.range N, symTrunc P (fun i => f i (n % q i)) k) -
      N * symTrunc P (fun i => (∑ r ∈ Finset.range (q i), f i r) / q i) k| ≤
      ∑ t ∈ P.powerset, if t.card ≤ k then
        ∏ i ∈ t, ∑ r ∈ Finset.range (q i), |f i r| else 0 := by
  classical
  unfold symTrunc
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro t ht
  by_cases hk : t.card ≤ k
  · simp only [hk, if_true, ← Finset.mul_sum]
    rw [mul_left_comm (N : ℝ), ← mul_sub, abs_mul]
    have hsign : |(-1 : ℝ)^t.card| = 1 := by simp
    rw [hsign, one_mul, Finset.prod_div_distrib, ← mul_div_assoc, ← div_mul_eq_mul_div]
    have ht' := Finset.mem_powerset.mp ht
    simpa only [Nat.cast_prod] using product_residue_transfer t q (fun i hi => hq i (ht' hi))
      (fun i hi j hj hij => hp (ht' hi) (ht' hj) hij) f N
  · simp [hk]

#print axioms truncated_residue_transfer
end OSP.Erdos413
