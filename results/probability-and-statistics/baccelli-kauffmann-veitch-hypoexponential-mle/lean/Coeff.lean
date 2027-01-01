import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace BKV
noncomputable def c (i n : ℕ) : ℝ :=
  ((n+i).factorial : ℝ) / ((n.factorial : ℝ) * ((2*(n+i)+1).factorial : ℝ))

theorem c_pos (i n : ℕ) : 0 < c i n := by
  unfold c
  positivity

theorem c_bound (i n : ℕ) : c i n ≤ 1/(n.factorial : ℝ) := by
  have h : ((n+i).factorial : ℝ) ≤ ((2*(n+i)+1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (show n+i ≤ 2*(n+i)+1 by omega)
  unfold c
  field_simp
  <;> linarith

theorem c_deriv (i n : ℕ) : c (i+1) n = ((n:ℝ)+1)*c i (n+1) := by
  unfold c
  rw [show n+1+i = n+(i+1) by omega, Nat.factorial_succ n]
  push_cast
  field_simp

theorem c_ratio (i n : ℕ) : c (i+1) n * (2*(2*((n:ℝ)+i)+3)) = c i n := by
  unfold c
  rw [show 2*(n+(i+1))+1 = (2*(n+i)+1)+1+1 by omega,
      show n+(i+1) = n+i+1 by omega, Nat.factorial_succ (n+i),
      Nat.factorial_succ (2*(n+i)+1+1), Nat.factorial_succ (2*(n+i)+1)]
  push_cast
  field_simp
  <;> ring

theorem c_decreasing (i n : ℕ) : c (i+1) n ≤ c i n := by
  have h : (1:ℝ) ≤ 2*(2*((n:ℝ)+i)+3) := by
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) i]
  exact (le_mul_of_one_le_right (c_pos (i+1) n).le h).trans_eq (c_ratio i n)

theorem c_initial : c 0 0 = 1 ∧ c 1 0 = 1/6 ∧ c 2 0 = 1/60 := by
  norm_num [c, Nat.factorial]
end BKV
