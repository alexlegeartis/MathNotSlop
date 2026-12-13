import BarrierCRT
open scoped BigOperators
namespace OSP.Erdos413
open scoped Classical in
theorem weighted_crt_patterns_error {ι T : Type*} (P : Finset ι) (q : ι → ℕ)
    (hq : ∀ i ∈ P, q i ≠ 0)
    (hp : Set.Pairwise (P : Set ι) (fun i j => (q i).Coprime (q j)))
    (A : Finset T) (a : T → ι → ℕ) (w : T → ℝ) (N : ℕ) :
    |(∑ k ∈ A, w k * (∑ n ∈ Finset.range N,
      if ∀ i ∈ P, n ≡ a k i [MOD q i] then (1:ℝ) else 0))
      - ((N:ℝ)/(∏ i ∈ P, q i : ℕ)) * (∑ k ∈ A, w k)| ≤
      ∑ k ∈ A, |w k| := by
  classical
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro k hk
  rw [mul_comm ((N:ℝ)/(∏ i ∈ P, q i : ℕ)) (w k), ← mul_sub, abs_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (crt_pattern_error P q (a k) hq hp N) (abs_nonneg (w k))

#print axioms weighted_crt_patterns_error
end OSP.Erdos413
