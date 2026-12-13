import Sieve
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs

open scoped BigOperators
namespace BalancedPrimeMass

theorem point_count_level (s : Finset ℕ) (hs : ∀ p∈s, Nat.Prime p) (n j : ℕ) :
    (∑ t ∈ s.powersetCard j, (if (∏ p∈t,p) ∣ n then (1 : ℤ) else 0)) =
      ((s.filter (fun p => p ∣ n)).card.choose j : ℤ) := by
  rw [Finset.sum_boole]
  norm_cast
  rw [← Finset.card_powersetCard j (s.filter (fun p => p ∣ n))]
  congr 1
  ext t
  simp only [Finset.mem_filter,Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨ht,hcard⟩,hd⟩
    exact ⟨fun p hp => Finset.mem_filter.mpr ⟨ht hp,
      (all_prime_dvd_iff t (fun q hq => hs q (ht hq)) n).mpr hd p hp⟩,hcard⟩
  · rintro ⟨ht,hcard⟩
    have hts : t ⊆ s := fun p hp => (Finset.mem_filter.mp (ht hp)).1
    exact ⟨⟨hts,hcard⟩,(all_prime_dvd_iff t (fun q hq => hs q (hts hq)) n).mp
      (fun p hp => (Finset.mem_filter.mp (ht hp)).2)⟩

theorem point_bonferroni (s : Finset ℕ) (hs : ∀ p∈s, Nat.Prime p) (n k : ℕ) :
    |(∑ j ∈ Finset.range (k+1), (-1 : ℤ)^j *
      (∑ t ∈ s.powersetCard j, (if (∏ p∈t,p) ∣ n then (1 : ℤ) else 0))) -
      (if ∀ p∈s, ¬ p ∣ n then (1 : ℤ) else 0)| ≤
      ∑ t ∈ s.powersetCard (k+1), (if (∏ p∈t,p) ∣ n then (1 : ℤ) else 0) := by
  simp_rw [point_count_level s hs]
  have hz : (∀ p∈s, ¬ p ∣ n) ↔ (s.filter (fun p => p ∣ n)).card = 0 := by
    rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  by_cases h : (s.filter (fun p => p ∣ n)).card = 0
  · rw [if_pos (hz.mpr h)]
    simp only [h]
    have hstep : ∀ j : ℕ, (-1 : ℤ)^j * (Nat.choose 0 j : ℤ) = if j = 0 then 1 else 0 := by
      intro j
      cases j with
      | zero => simp
      | succ j => simp
    simp_rw [hstep]
    simp
  · rw [if_neg (fun h' => h (hz.mp h')),sub_zero]
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero h
    rw [hm,Int.alternating_sum_range_choose_eq_choose,abs_mul]
    simp only [abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    rw [Nat.choose_succ_succ]; omega

open scoped Classical in
theorem truncated_sieve_error (s : Finset ℕ) (hs : ∀ p∈s, Nat.Prime p) (x k : ℕ) :
    |(∑ j ∈ Finset.range (k+1), (-1 : ℤ)^j *
       ∑ t∈s.powersetCard j, (x / (∏ p∈t,p) : ℕ)) -
       (((Finset.Icc 1 x).filter (fun n => ∀ p∈s, ¬ p ∣ n)).card : ℤ)| ≤
       ∑ t∈s.powersetCard (k+1), (x / (∏ p∈t,p) : ℕ) := by
  classical
  let f (n j : ℕ) := ∑ t∈s.powersetCard j, (if (∏ p∈t,p) ∣ n then (1 : ℤ) else 0)
  have level (j : ℕ) :
      (∑ n∈Finset.Icc 1 x, f n j) = ∑ t∈s.powersetCard j, (x / (∏ p∈t,p) : ℕ) := by
    dsimp [f]
    rw [Finset.sum_comm, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.sum_boole, card_multiples]
    exact Finset.prod_pos (fun p hp => (hs p ((Finset.mem_powersetCard.mp ht).1 hp)).pos)
  rw [← level (k+1), ← Finset.sum_boole]
  simp_rw [← level,Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro n _
  exact point_bonferroni s hs n k

#print axioms truncated_sieve_error
end BalancedPrimeMass
