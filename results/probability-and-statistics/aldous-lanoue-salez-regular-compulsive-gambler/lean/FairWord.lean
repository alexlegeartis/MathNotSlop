import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Filter Topology
namespace FairWord
theorem scaled (d k : ℕ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => ((d*n).descFactorial k : ℝ) / (n:ℝ)^k)
      atTop (𝓝 ((d:ℝ)^k)) := by
  induction k with
  | zero => simp [Nat.descFactorial, tendsto_const_nhds]
  | succ k ih =>
    have h : Tendsto (fun n : ℕ => (d:ℝ) - (k:ℝ) / n) atTop (𝓝 (d:ℝ)) := by
      simpa using (tendsto_const_nhds (x := (d:ℝ))).sub
        (tendsto_const_div_atTop_nhds_zero_nat (k:ℝ))
    rw [pow_succ (d:ℝ), mul_comm]
    apply (h.mul ih).congr'
    filter_upwards [eventually_ge_atTop (k+1)] with n hn
    have hkn : k ≤ d*n := le_trans (by omega : k ≤ n) (Nat.le_mul_of_pos_left n hd)
    have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hkn, pow_succ]
    field_simp
    <;> ring
theorem fair (i j : ℕ) :
    Tendsto (fun n : ℕ => (n.descFactorial i : ℝ) * n.descFactorial j /
      ( (2*n).descFactorial (i+j) : ℝ)) atTop (𝓝 ((1/2:ℝ)^(i+j))) := by
  have h := ((scaled 1 i (by decide)).mul (scaled 1 j (by decide))).div
    (scaled 2 (i+j) (by decide)) (by simp)
  simp only [one_mul, Nat.cast_one, Nat.cast_ofNat, one_pow] at h
  rw [div_pow, one_pow]
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  try dsimp
  rw [pow_add, div_mul_div_comm, div_div_div_cancel_right₀ (mul_ne_zero (pow_ne_zero i hn') (pow_ne_zero j hn'))]
end FairWord
