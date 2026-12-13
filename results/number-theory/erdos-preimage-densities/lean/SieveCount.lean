import SquarefreeCollision
import Mathlib.Data.Nat.ModEq

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open scoped BigOperators
namespace ErdosMultiplicity

theorem affine_hits_card (N a b m : ℕ) (hc : Nat.Coprime m a) :
    ((Finset.range N).filter (fun k => m∣a*k+b)).card ≤ N/m+1 := by
  calc
    _ ≤ (Finset.range (N/m+1)).card := by
      apply Finset.card_le_card_of_injOn (fun k => k/m)
      · intro x hx
        have H := Nat.div_le_div_right (Finset.mem_range.mp (Finset.mem_filter.mp hx).1).le (c:=m)
        exact Finset.mem_range.mpr (by change x/m<N/m+1;omega)
      · intro x hx y hy hd
        have Hx := Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp hx).2
        have Hy := Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp hy).2
        have H := Nat.ModEq.add_right_cancel' b (Hx.trans Hy.symm)
        have hxy := Nat.ModEq.cancel_left_of_coprime hc H
        change x%m=y%m at hxy
        change x/m=y/m at hd
        calc
          x = x%m+m*(x/m) := (Nat.mod_add_div x m).symm
          _ = y%m+m*(y/m) := by rw [hxy,hd]
          _ = y := Nat.mod_add_div y m
    _ = _ := Finset.card_range _

theorem affine_square_hits_card (N p b : ℕ) (hp : p.Prime) (hne : p≠2) :
    ((Finset.range N).filter (fun k => p^2∣8*k+b)).card ≤ N/(p^2)+1 := by
  apply affine_hits_card
  have H := Nat.coprime_primes hp Nat.prime_two |>.2 hne
  change Nat.Coprime (p^2) (2^3)
  exact (H.pow_left 2).pow_right 3

theorem odds_reciprocal_tail_bound (K : ℕ) :
    (∑ p∈Finset.range K, (1:ℝ)/((2*(p:ℝ)+3)^2))≤1/4 := by
  have h (K : ℕ) : (∑ p∈Finset.range K, (1:ℝ)/((2*(p:ℝ)+3)^2))
      ≤ (1-(1:ℝ)/((K:ℝ)+1))/4 := by
    induction K with
    | zero => norm_num
    | succ K ih =>
      rw [Finset.sum_range_succ,Nat.cast_succ]
      have hp : (0:ℝ)<(K:ℝ)+1 := by positivity
      have hq : (0:ℝ)<(K:ℝ)+2 := by positivity
      have hr : (0:ℝ)<2*(K:ℝ)+3 := by positivity
      have hstep : 1/(2*(K:ℝ)+3)^2 ≤ (1/((K:ℝ)+1)-1/((K:ℝ)+2))/4 := by
        apply le_of_mul_le_mul_right ?_ (show 0<((K:ℝ)+1)*((K:ℝ)+2)*(2*(K:ℝ)+3)^2 by positivity)
        field_simp
        nlinarith
      have h₂ : (K:ℝ)+1+1=(K:ℝ)+2 := by ring
      rw [h₂]
      linarith
  have hh : (0:ℝ)≤1/((K:ℝ)+1) := by positivity
  linarith [h K]

#print axioms affine_square_hits_card
#print axioms odds_reciprocal_tail_bound
end ErdosMultiplicity
