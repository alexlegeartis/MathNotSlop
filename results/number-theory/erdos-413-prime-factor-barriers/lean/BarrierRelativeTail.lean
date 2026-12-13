import BarrierVectorCRT
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
open scoped BigOperators
namespace OSP.Erdos413

theorem relative_tail_from_whole_vacancy {J P : Type*} [Fintype P]
    (t : P → Option J) (v : P → ℝ) (hv : ∀ p, v p ∈ Set.Icc (0:ℝ) 1)
    (tail δ : ℝ) (hδ : 0 ≤ δ)
    (hTail : tail ≤ δ * ∏ p : P, v p) :
    (1-δ) * (∏ p ∈ vacant t, v p) ≤ (∏ p ∈ vacant t, v p) - tail := by
  classical
  have B : (∏ p : P, v p) ≤ ∏ p ∈ vacant t, v p :=
    Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ _) (fun p _ => (hv p).1)
      (fun p _ _ => (hv p).2)
  have he := hTail.trans (mul_le_mul_of_nonneg_left B hδ)
  rw [sub_mul, one_mul]
  exact sub_le_sub_left he _

theorem aggregate_relative_lower {T : Type*} (S : Finset T) (A B tail err : T → ℝ)
    (n δ mass maxError : ℝ) (hn : 0 ≤ n) (hδ : δ ≤ 1)
    (hA : ∀ t ∈ S, 0 ≤ A t)
    (htail : ∀ t ∈ S, tail t ≤ δ * B t)
    (hmass : mass ≤ ∑ t ∈ S, A t * B t)
    (herr : (∑ t ∈ S, err t) ≤ maxError) :
    n * ((1-δ) * mass) - maxError ≤
      ∑ t ∈ S, (n * (A t * (B t - tail t)) - err t) := by
  calc
    _ ≤ n * ((1-δ) * ∑ t ∈ S, A t * B t) - (∑ t ∈ S, err t) :=
      sub_le_sub (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmass (sub_nonneg.mpr hδ)) hn) herr
    _ = ∑ t ∈ S, (n * (A t * ((1-δ)*B t)) - err t) := by
      simp only [Finset.mul_sum, Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      ac_rfl
    _ ≤ _ := Finset.sum_le_sum fun t ht => by
      apply sub_le_sub_right
      apply mul_le_mul_of_nonneg_left _ hn
      apply mul_le_mul_of_nonneg_left _ (hA t ht)
      rw [sub_mul, one_mul]
      exact sub_le_sub_left (htail t ht) _

#print axioms aggregate_relative_lower
end OSP.Erdos413
