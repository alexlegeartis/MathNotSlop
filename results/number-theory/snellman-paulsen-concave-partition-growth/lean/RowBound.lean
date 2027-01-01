import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
open Finset
namespace SPRow
def cell (L j k : ℕ) : ℕ :=
  min (2^(4*L+j)*2^(4*L-k)) (2^(4*L+k)*2^(4*L-j))
private lemma prefixBound (L j m : ℕ) (hj : j ≤ L) (hm : m ≤ L+1) :
    (∑ k ∈ range m, cell L j k) ≤
      if m ≤ j then 2^(4*L+m)*2^(4*L-j)
      else 3*(2^(4*L))^2 - 2^(4*L+j)*2^(4*L-(m-1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    specialize ih (by omega)
    rw [sum_range_succ]
    have h₁ := min_le_left (2^(4*L+j)*2^(4*L-m):ℕ) (2^(4*L+m)*2^(4*L-j))
    have h₂ := min_le_right (2^(4*L+j)*2^(4*L-m):ℕ) (2^(4*L+m)*2^(4*L-j))
    change cell L j m ≤ _ at h₁ h₂
    have diag : 2^(4*L+j)*2^(4*L-j) = (2^(4*L):ℕ)^2 := by
      rw [← pow_add,← pow_mul]; congr 1; omega
    by_cases h : m < j
    · rw [if_pos (by omega : m ≤ j)] at ih
      rw [if_pos (by omega : m+1 ≤ j),← Nat.add_assoc,pow_succ]
      nlinarith
    · by_cases he : m = j
      · subst m
        rw [if_pos le_rfl,diag] at ih
        rw [if_neg (by omega : ¬ j+1 ≤ j),Nat.add_sub_cancel,diag]
        rw [diag] at h₁
        omega
      · rw [if_neg (by omega : ¬ m ≤ j)] at ih
        rw [if_neg (by omega : ¬ m+1 ≤ j),Nat.add_sub_cancel]
        have e : 2^(4*L+j)*2^(4*L-(m-1)) = 2*(2^(4*L+j)*2^(4*L-m):ℕ) := by
          rw [show 4*L-(m-1)=4*L-m+1 by omega,pow_succ]; ring
        have le : 2^(4*L+j)*2^(4*L-(m-1)) ≤ (2^(4*L):ℕ)^2 := by
          rw [← diag]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
        rw [e] at ih le
        omega

lemma row (L j : ℕ) (hj : j ≤ L) :
    (∑ k ∈ Finset.Icc 1 L, min (2^(4*L+j)*2^(4*L-k)) (2^(4*L+k)*2^(4*L-j)) : ℕ)
      ≤ 3*(2^(4*L))^2 := by
  have H := prefixBound L j (L+1) hj le_rfl
  rw [if_neg (by omega : ¬ L+1 ≤ j)] at H
  have sub : Finset.Icc 1 L ⊆ range (L+1) := by
    intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2)
  exact (sum_le_sum_of_subset_of_nonneg (f := cell L j) sub
    (fun _ _ _ => Nat.zero_le _)).trans (H.trans (Nat.sub_le _ _))
end SPRow
