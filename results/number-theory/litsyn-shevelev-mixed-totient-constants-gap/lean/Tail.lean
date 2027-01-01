import Compare
import Mathlib.Algebra.BigOperators.Intervals

noncomputable section
open scoped BigOperators Topology
open Filter Finset

namespace LS

def deficit (n : ℕ) : ℝ := if Nat.Prime n ∧ 7 < n then ell (n : ℝ) else 0

def smallPrimes : Finset ℕ :=
  {11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}

theorem smallPrime_filter :
    (range 101).filter (fun n : ℕ => Nat.Prime n ∧ 7 < n) = smallPrimes := by
  decide

theorem smallPrime_sum : ∑ p ∈ smallPrimes, ell (p : ℝ) ≤ (3272 : ℝ)/1000000 := by
  norm_num [smallPrimes, ell, Finset.sum_insert, Finset.mem_insert, Finset.notMem_empty,
    Finset.sum_singleton]

theorem deficit_nonneg (n : ℕ) : 0 ≤ deficit n := by
  unfold deficit
  split_ifs with h
  · exact ell_nonneg (by exact_mod_cast h.1.two_le)
  · norm_num

theorem deficit_le_one (n : ℕ) : deficit n ≤ 1 := by
  unfold deficit
  split_ifs with h
  · exact ell_le_one (by exact_mod_cast h.1.two_le)
  · norm_num

theorem deficit_small_sum : ∑ n ∈ range 101, deficit n ≤ (3272 : ℝ)/1000000 := by
  unfold deficit
  rw [← Finset.sum_filter, smallPrime_filter]
  exact smallPrime_sum

-- Telescoping comparison replaces the integral estimate in the note.
def tel (n : ℕ) : ℝ := 1/((n : ℝ)-1)^2 - 1/(n : ℝ)^2

theorem cube_le_tel {p : ℝ} (hp : 2 ≤ p) :
    2/p^3 ≤ 1/(p-1)^2 - 1/p^2 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p-1 := by linarith
  have hden : 0 < p^3*(p-1)^2 := by positivity
  apply (mul_le_mul_iff_right₀ hden).mp
  field_simp [ne_of_gt hp0, ne_of_gt hp1]
  nlinarith [sq_nonneg p]

theorem deficit_le_tel {n : ℕ} (hn : 101 ≤ n) : deficit n ≤ tel n := by
  have hp : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  unfold deficit tel
  split_ifs with h
  · exact (ell_lt hp).le.trans (cube_le_tel hp)
  · exact (by positivity : 0 ≤ 2/(n:ℝ)^3).trans (cube_le_tel hp)

theorem tel_sum (n : ℕ) :
    ∑ j ∈ range n, tel (j+101) = 1/(100:ℝ)^2-1/((n:ℝ)+100)^2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, tel]
    push_cast
    rw [show (n:ℝ)+101-1 = (n:ℝ)+100 by ring,
      show (n:ℝ)+1+100 = (n:ℝ)+101 by ring]
    ring

theorem tail_tel_sum (N : ℕ) (hN : 101 ≤ N) :
    ∑ n ∈ Ico 101 N, tel n ≤ 1/(100:ℝ)^2 := by
  rw [Finset.sum_Ico_eq_sum_range]; simp_rw [Nat.add_comm 101]
  have h := tel_sum (N-101)
  rw [h]
  have : 0 ≤ 1/(((N-101:ℕ):ℝ)+100)^2 := by positivity
  linarith

theorem deficit_sum_bound (s : Finset ℕ) :
    ∑ n ∈ s, deficit n ≤ (3372 : ℝ)/1000000 := by
  let sL := s.filter (fun n => n < 101)
  let sR := s.filter (fun n => ¬ n < 101)
  have he : (∑ n ∈ sL, deficit n) + (∑ n ∈ sR, deficit n) =
      ∑ n ∈ s, deficit n := Finset.sum_filter_add_sum_filter_not s _ _
  have hL : sL ⊆ range 101 := by
    intro n hn
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
  have hLS : ∑ n ∈ sL, deficit n ≤ (3272:ℝ)/1000000 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hL (fun n _ _ => deficit_nonneg n)).trans
      deficit_small_sum
  let N := max 101 (s.sup id + 1)
  have hN : 101 ≤ N := le_max_left _ _
  have hR : sR ⊆ Ico 101 N := by
    intro n hn
    have hh := Finset.mem_filter.mp hn
    apply Finset.mem_Ico.mpr
    constructor
    · omega
    · have hsup : n ≤ s.sup id := Finset.le_sup (f := id) hh.1
      exact lt_of_lt_of_le (Nat.lt_succ_of_le hsup) (le_max_right _ _)
  have hRS : ∑ n ∈ sR, deficit n ≤ 1/(100:ℝ)^2 := by
    calc
      ∑ n ∈ sR, deficit n ≤ ∑ n ∈ Ico 101 N, deficit n :=
        Finset.sum_le_sum_of_subset_of_nonneg hR (fun n _ _ => deficit_nonneg n)
      _ ≤ ∑ n ∈ Ico 101 N, tel n :=
        Finset.sum_le_sum (fun n hn => deficit_le_tel (Finset.mem_Ico.mp hn).1)
      _ ≤ 1/(100:ℝ)^2 := tail_tel_sum N hN
  rw [← he]
  linarith

theorem tail_product_bound :
    1-(3372:ℝ)/1000000 ≤ ∏' n : ℕ, (1-deficit n) :=
  one_sub_sum_bound_le_tprod deficit _ deficit_nonneg deficit_le_one deficit_sum_bound

end LS
