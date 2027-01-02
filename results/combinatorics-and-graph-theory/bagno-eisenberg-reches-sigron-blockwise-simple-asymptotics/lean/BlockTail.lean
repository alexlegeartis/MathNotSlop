import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace BlockTail
open Finset
noncomputable def term (n j : ℕ) : ℝ := ((n-j+1:ℕ):ℝ)^2 / n.choose j
lemma half {n k j : ℕ} (a : k ≤ j) (b : j ≤ n/2) : n.choose k ≤ n.choose j := by
  induction j, a using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
lemma lower (n k j : ℕ) (a : k ≤ j) (b : j+k ≤ n) :
    (n:ℝ)^k ≤ (2:ℝ)^k * k.factorial * n.choose j := by
  have h : n.choose k ≤ n.choose j := by
    by_cases h : j ≤ n/2
    · exact half a h
    rw [← Nat.choose_symm (show j ≤ n by omega)]
    exact half (by omega) (by omega)
  have l : ((n+1-k:ℕ):ℝ)^k / k.factorial ≤ (n.choose k : ℝ) := Nat.pow_le_choose k n
  have m : (n:ℝ) ≤ 2 * ((n+1-k:ℕ):ℝ) := by exact_mod_cast (show n ≤ 2*(n+1-k) by omega)
  have d := (div_le_iff₀ (show (0:ℝ)<k.factorial by exact_mod_cast Nat.factorial_pos k)).mp
    (l.trans (show (n.choose k:ℝ) ≤ n.choose j by exact_mod_cast h))
  calc
    _ ≤ (2 * ((n+1-k:ℕ):ℝ))^k := pow_le_pow_left₀ (by positivity) m _
    _ = 2^k * ((n+1-k:ℕ):ℝ)^k := mul_pow _ _ _
    _ ≤ 2^k * ((n.choose j:ℝ) * k.factorial) := mul_le_mul_of_nonneg_left d (by positivity)
    _ = _ := by ring
lemma scaled {n k j : ℕ} (a : k ≤ j) (b : j+k ≤ n) :
    term n j * (n:ℝ)^k ≤ ((n-j+1:ℕ):ℝ)^2 * (2^k * k.factorial) := by
  have h : (0:ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos (show j≤n by omega)
  unfold term
  rw [div_mul_eq_mul_div,div_le_iff₀ h,mul_assoc]
  exact mul_le_mul_of_nonneg_left (lower n k j a b) (by positivity)
lemma tail (n : ℕ) (hn : 16 ≤ n) :
    ∑ j ∈ Icc 7 (n-5), term n j ≤ 12000000 / (n:ℝ)^5 := by
  have h : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have aux (j : ℕ) (hj : j ∈ Icc 7 (n-5)) :
      term n j * (n:ℝ)^5 ≤ 10321920 / (n:ℝ) +
        (if j=7 then 645120 else 0) + (if j∈Icc (n-7) (n-5) then 245760 else 0) := by
    obtain ⟨l,u⟩ := mem_Icc.mp hj
    have m : ((n-j+1:ℕ):ℝ)^2 ≤ (n:ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show n-j+1 ≤ n by omega)) _
    by_cases e : j=7
    · rw [if_pos e]
      have r := scaled (n:=n) (j:=j) (k:=7) l (by omega)
      norm_num [Nat.factorial] at r m
      have t : term n j * (n:ℝ)^5 ≤ 645120 := by
        apply le_of_mul_le_mul_right _ (pow_pos h 2)
        nlinarith only [r,m]
      exact t.trans (by split <;> linarith [show (0:ℝ) ≤ 10321920/n by positivity])
    rw [if_neg e,add_zero]
    by_cases w : j∈Icc (n-7) (n-5)
    · rw [if_pos w]
      have z := (mem_Icc.mp w).1
      have r := scaled (n:=n) (j:=j) (k:=5) (by omega) (by omega)
      have t : ((n-j+1:ℕ):ℝ)^2 ≤ (8:ℝ)^2 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show n-j+1 ≤ 8 by omega)) _
      norm_num [Nat.factorial] at r m
      norm_num at t
      linarith [show (0:ℝ) ≤ 10321920/n by positivity]
    rw [if_neg w,add_zero,le_div_iff₀ h]
    simp only [mem_Icc] at w
    have r := scaled (n:=n) (j:=j) (k:=8) (by omega) (by omega)
    norm_num [Nat.factorial] at r m
    apply le_of_mul_le_mul_right _ (pow_pos h 2)
    nlinarith only [r,m]
  rw [le_div_iff₀ (pow_pos h 5),Finset.sum_mul]
  refine (sum_le_sum aux).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq',←sum_filter,sum_const,nsmul_eq_mul]
  have sub : (Icc 7 (n-5)).filter (fun j => j ∈ Icc (n-7) (n-5)) ⊆ Icc (n-7) (n-5) :=
    fun _ hj => (mem_filter.mp hj).2
  have r : (((Icc 7 (n-5)).filter (fun j => j ∈ Icc (n-7) (n-5))).card:ℝ) ≤ 3 := by
    exact_mod_cast (card_le_card sub).trans (show (Icc (n-7) (n-5)).card ≤ 3 by rw [Nat.card_Icc]; omega)
  have m : ((Icc 7 (n-5)).card:ℝ) ≤ n := by
    exact_mod_cast (show (Icc 7 (n-5)).card ≤ n by rw [Nat.card_Icc]; omega)
  have z := mul_le_mul_of_nonneg_right m (show (0:ℝ) ≤ 10321920/n by positivity)
  rw [mul_div_cancel₀ _ h.ne'] at z
  split <;> linarith
end BlockTail
