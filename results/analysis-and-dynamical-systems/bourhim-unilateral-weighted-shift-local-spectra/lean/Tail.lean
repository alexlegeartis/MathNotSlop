import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic
open Finset
namespace ShiftCoord
lemma tay_term {a w : ℂ} {A q : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q)
    (n : ℕ) (ha : ‖a‖ ≤ A*4^n) (hw : 4*‖w‖ ≤ q) :
    ‖a * w^n‖ ≤ A*q^n := by
  rw [norm_mul, norm_pow]
  calc
    _ ≤ A*4^n * ‖w‖^n := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = A * (4*‖w‖)^n := by rw [mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw n) hA

theorem tay_tail {a : ℕ → ℂ} {w h : ℂ} {A q : ℝ} (hA : 0 ≤ A)
    (ha : ∀ n, ‖a n‖ ≤ A*4^n) (hw : 4*‖w‖ ≤ q) (hq : q < 1)
    (hs : HasSum (fun n => a n * w^n) h) (k : ℕ) :
    ‖h - ∑ l ∈ range (k+1), a l * w^l‖ ≤ A*q^(k+1)/(1-q) := by
  have h0 : 0 ≤ q := le_trans (by positivity) hw
  have ht := (hasSum_nat_add_iff' (k+1)).mpr hs
  rw [div_eq_mul_inv]
  apply ht.norm_le_of_bounded ((hasSum_geometric_of_lt_one h0 hq).mul_left (A*q^(k+1)))
  intro i
  simpa only [pow_add, mul_assoc, mul_comm, mul_left_comm] using
    tay_term hA h0 (i+(k+1)) (ha (i+(k+1))) hw

theorem tay_circle {a : ℕ → ℂ} {z : ℂ} {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ n, ‖a n‖ ≤ A*4^n) (hz : ‖z‖ = 1) (k : ℕ) :
    ‖∑ l ∈ range (k+1), a l * (z-1/2)^l‖ ≤ A * ∑ l ∈ range (k+1), (6:ℝ)^l := by
  rw [mul_sum]
  apply norm_sum_le_of_le
  intro i _
  apply tay_term hA (by norm_num) i (ha i)
  have he := norm_sub_le z (1/2 : ℂ)
  rw [hz] at he
  norm_num at he
  linarith
end ShiftCoord
