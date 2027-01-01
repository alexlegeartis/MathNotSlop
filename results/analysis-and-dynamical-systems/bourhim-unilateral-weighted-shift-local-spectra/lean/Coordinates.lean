import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace ShiftCoord
open Finset
theorem partial_sum (β w x g : ℕ → ℂ) (z : ℂ)
    (hb : ∀ n, β (n+1) = w n * β n) (hn : ∀ n, β n ≠ 0)
    (h0 : -z * g 0 = x 0)
    (hs : ∀ n, w n * g n - z * g (n+1) = x (n+1)) (n : ℕ) :
    β n * (∑ k ∈ range (n+1), (x k / β k) * z^k) = -(z^(n+1) * g n) := by
  induction n with
  | zero =>
    simp only [zero_add, sum_range_one, pow_zero, mul_one, pow_one]
    rw [← h0]
    field_simp [hn 0]
    <;> ring
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    have he : β (n+1) * (x (n+1) / β (n+1) * z^(n+1)) = x (n+1) * z^(n+1) := by
      field_simp [hn (n+1)]
    rw [he, hb n, mul_assoc (w n), ih, ← hs n, pow_succ z (n+1)]
    ring

theorem trivial_kernel (w g : ℕ → ℂ) (hw : ∀ n, w n ≠ 0) (z : ℂ)
    (h0 : -z * g 0 = 0)
    (hs : ∀ n, w n * g n - z * g (n+1) = 0) : ∀ n, g n = 0 := by
  by_cases hz : z = 0
  · intro n
    exact (mul_eq_zero.mp (show w n * g n = 0 by simpa [hz] using hs n)).resolve_left (hw n)
  · intro n
    induction n with
    | zero => exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr hz)
    | succ n ih =>
      have h := (sub_eq_zero.mp (hs n)).symm
      rw [ih,mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hz
end ShiftCoord
