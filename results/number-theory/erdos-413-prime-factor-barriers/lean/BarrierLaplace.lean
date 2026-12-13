import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
open scoped BigOperators
namespace OSP.Erdos413

theorem pointwise_weight {J : Type*} (s : Finset J) (z : J → ℝ)
    (k X : J → ℕ) (hz0 : ∀ j ∈ s, 0 ≤ z j)
    (hz1 : ∀ j ∈ s, z j ≤ 1) (hX : ∀ j ∈ s, X j ≤ k j) :
    (∏ j ∈ s, z j ^ k j) ≤ ∏ j ∈ s, z j ^ X j := by
  apply Finset.prod_le_prod
  · intro j hj
    exact pow_nonneg (hz0 j hj) _
  · intro j hj
    exact pow_le_pow_of_le_one (hz0 j hj) (hz1 j hj) (hX j hj)

theorem weighted_event_bound {I J : Type*} (A : Finset I) (s : Finset J)
    (z : J → ℝ) (k : J → ℕ) (X : I → J → ℕ)
    (hz0 : ∀ j ∈ s, 0 < z j) (hz1 : ∀ j ∈ s, z j ≤ 1) :
    (A.filter (fun i => ∀ j ∈ s, X i j ≤ k j)).card ≤
        (∑ i ∈ A, ∏ j ∈ s, z j ^ X i j) / ∏ j ∈ s, z j ^ k j := by
  classical
  let G := A.filter (fun i => ∀ j ∈ s, X i j ≤ k j)
  let W : I → ℝ := fun i => ∏ j ∈ s, z j ^ X i j
  let c : ℝ := ∏ j ∈ s, z j ^ k j
  have hc : 0 < c := Finset.prod_pos fun j hj => pow_pos (hz0 j hj) _
  change (G.card : ℝ) ≤ (∑ i ∈ A, W i) / c
  apply (le_div_iff₀ hc).2
  calc
    (G.card : ℝ) * c = ∑ _i ∈ G, c := by simp
    _ ≤ ∑ i ∈ G, W i := by
      apply Finset.sum_le_sum
      intro i hi
      exact pointwise_weight s z k (X i) (fun j hj => (hz0 j hj).le) hz1
        (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i ∈ A, W i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro i _ _
      exact Finset.prod_nonneg fun j hj => pow_nonneg (hz0 j hj).le _

#print axioms weighted_event_bound
end OSP.Erdos413
