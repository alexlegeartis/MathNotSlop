import Bonferroni
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace BalancedPrimeMass

private theorem rat_div_round (x d : ℕ) : |(x/d : ℚ) - (x/d : ℕ)| ≤ 1 := by
  have h : ⌊(x / d : ℚ)⌋ = ((x/d : ℕ) : ℤ) := by
    simpa only [Int.natCast_ediv] using Rat.floor_natCast_div_natCast x d
  have hlo := Int.floor_le (x / d : ℚ)
  have hhi := Int.lt_floor_add_one (x / d : ℚ)
  rw [h] at hlo hhi
  simp only [Int.cast_natCast] at hlo hhi
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

open scoped Classical in
theorem truncated_sieve_with_floors (s : Finset ℕ) (hs : ∀ p∈s, Nat.Prime p) (x k : ℕ) :
    |(∑ j ∈ Finset.range (k+1), (-1 : ℚ)^j *
       ∑ t∈s.powersetCard j, (x : ℚ)/(∏ p∈t,p : ℕ)) -
       (((Finset.Icc 1 x).filter (fun n => ∀ p∈s, ¬ p ∣ n)).card : ℚ)| ≤
       (∑ j∈Finset.range (k+1), (s.card.choose j : ℚ)) +
       ∑ t∈s.powersetCard (k+1), (x : ℚ)/(∏ p∈t,p : ℕ) := by
  classical
  let a : ℚ := ∑ j ∈ Finset.range (k+1), (-1 : ℚ)^j *
       ∑ t∈s.powersetCard j, (x : ℚ)/(∏ p∈t,p : ℕ)
  let b : ℚ := ∑ j ∈ Finset.range (k+1), (-1 : ℚ)^j *
       ∑ t∈s.powersetCard j, ((x / (∏ p∈t,p) : ℕ) : ℚ)
  let c : ℚ := (((Finset.Icc 1 x).filter (fun n => ∀ p∈s, ¬ p ∣ n)).card : ℚ)
  change |a-c| ≤ _
  have hround : |a-b| ≤ ∑ j∈Finset.range (k+1), (s.card.choose j : ℚ) := by
    dsimp [a,b]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro j _
    rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hones : (∑ _t ∈ s.powersetCard j, (1 : ℚ)) = (s.card.choose j : ℚ) := by
      simp [Finset.card_powersetCard]
    rw [← hones]
    exact Finset.sum_le_sum (fun t _ => rat_div_round x (∏ p∈t,p))
  have hcount : |b-c| ≤ ∑ t∈s.powersetCard (k+1), ((x/(∏ p∈t,p) : ℕ) : ℚ) := by
    dsimp [b,c]
    have hi := (@Int.cast_le ℚ _ _ _ _).mpr (truncated_sieve_error s hs x k)
    simp only [Int.cast_abs, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, Nat.cast_sum] at hi
    exact hi
  have htail : |b-c| ≤ ∑ t∈s.powersetCard (k+1), (x : ℚ)/(∏ p∈t,p : ℕ) :=
    hcount.trans (Finset.sum_le_sum (fun _ _ => Nat.cast_div_le))
  calc
    |a-c| = |(a-b)+(b-c)| := by congr 1; linarith
    _ ≤ |a-b|+|b-c| := abs_add_le _ _
    _ ≤ _ := add_le_add hround htail

#print axioms truncated_sieve_with_floors
end BalancedPrimeMass
