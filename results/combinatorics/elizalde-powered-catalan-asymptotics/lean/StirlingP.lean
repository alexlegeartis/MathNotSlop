import Product
import Mathlib.Tactic.Ring
open Finset
namespace PoweredCatalan
noncomputable section
def sw (n k j : ℕ) : ℝ :=
  (-1:ℝ)^(k-j)*(j:ℝ)^n / ((j.factorial:ℝ)*((k-j).factorial:ℝ))
def ss (n k : ℕ) : ℝ := ∑ j ∈ range (k+1), sw n k j

lemma ss_zero (k : ℕ) : ss 0 (k+1) = 0 := by
  let m := k+1
  have H : (m.factorial:ℝ)*ss 0 m = ((1:ℝ)+(-1))^m := by
    rw [ss,Finset.mul_sum,add_pow]
    apply Finset.sum_congr rfl
    intro j hj
    have HJ : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
    have E : (m.choose j:ℝ)*(j.factorial:ℝ)*((m-j).factorial:ℝ) = (m.factorial:ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial HJ
    have hp : (j.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    have hq : ((m-j).factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m-j)
    rw [sw,← E,one_pow,pow_zero]
    field_simp
    <;> ring
  have hn : (m.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  rw [add_neg_cancel,zero_pow (show m ≠ 0 by unfold m; omega)] at H
  exact (mul_eq_zero.mp H).resolve_left hn

lemma sw_step (n k j : ℕ) (hj : j ≤ k) :
    sw (n+1) (k+1) j = ((k:ℝ)+1)*sw n (k+1) j + sw n k j := by
  have E : ((k-j:ℕ):ℝ) + (j:ℝ) = k := by exact_mod_cast Nat.sub_add_cancel hj
  have hp : (j.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hq : ((k-j).factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k-j)
  have ht : 0 < ((k-j:ℕ):ℝ)+1 := by positivity
  unfold sw
  rw [show k+1-j=k-j+1 by omega, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
    pow_succ (-1:ℝ), pow_succ (j:ℝ)]
  field_simp
  <;> rw [← E] <;> ring

lemma ss_step (n k : ℕ) :
    ss (n+1) (k+1) = ((k:ℝ)+1)*ss n (k+1) + ss n k := by
  unfold ss
  rw [sum_range_succ _ (k+1),sum_range_succ _ (k+1),mul_add,Finset.mul_sum]
  have E : sw (n+1) (k+1) (k+1) = ((k:ℝ)+1)*sw n (k+1) (k+1) := by
    unfold sw
    rw [pow_succ (↑(k+1):ℝ),Nat.cast_succ]
    ring
  rw [E,add_right_comm (∑ j ∈ range (k+1), ((k:ℝ)+1)*sw n (k+1) j),← Finset.sum_add_distrib]
  exact congrArg (fun z => z + ((k:ℝ)+1)*sw n (k+1) (k+1))
    (Finset.sum_congr rfl fun j hj => sw_step n k j (Nat.le_of_lt_succ (mem_range.mp hj)))

lemma ss_above (n k : ℕ) (hk : n < k) : ss n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => exact ss_zero k
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [ss_step,ih (k+1) (by omega),ih k (by omega),mul_zero,add_zero]

lemma ss_diag (n : ℕ) : ss n n = 1 := by
  induction n with
  | zero => simp [ss,sw]
  | succ n ih => rw [ss_step,ss_above n (n+1) (by omega),ih,mul_zero,zero_add]

lemma P_explicit (d m : ℕ) : (P d (m+1):ℝ) =
    ∑ j ∈ range (m+1), (-1:ℝ)^(m-j)*(j:ℝ)^(m+d) /
      ((j.factorial:ℝ)*((m-j).factorial:ℝ)) := by
  change (P d (m+1):ℝ) = ss (m+d) m
  induction d generalizing m with
  | zero => simp [P0,ss_diag]
  | succ d ih =>
    induction m with
    | zero => simp [P_step,P_zero,ss,sw]
    | succ m im =>
      rw [P_step d (m+1),Nat.cast_add,Nat.cast_mul,im,ih (m+1),
        show m.succ+d.succ=(m.succ+d)+1 by omega,ss_step,
        show m.succ+d=m+d.succ by omega,Nat.cast_succ]
      ring
end
end PoweredCatalan
