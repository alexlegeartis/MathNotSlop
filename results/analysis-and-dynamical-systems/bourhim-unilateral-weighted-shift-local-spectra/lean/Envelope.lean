import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
open Real
namespace ShiftCoord
lemma block_envelope {D n : ℕ} {β P : ℝ} (hb : 0 ≤ β) (hp : 0 ≤ P)
    (h : (n ≤ D ∧ β ≤ exp (-8*(D:ℝ)) ∧ P ≤ 4*exp (3*(D:ℝ))) ∨
         (n ≤ 2*D ∧ β ≤ 1 ∧ P ≤ exp (-8*(D:ℝ)))) :
    β * P * 4^(n+1) ≤ 16 * exp (-2*(n:ℝ)) := by
  have he : β * P ≤ 4 * exp (-4*(n:ℝ)) := by
    rcases h with ⟨hl,hu,hv⟩ | ⟨hl,hu,hv⟩
    · refine (mul_le_mul hu hv hp (exp_pos _).le).trans ?_
      rw [mul_left_comm, ← exp_add]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply exp_le_exp.mpr
      linarith [show (n:ℝ) ≤ D by exact_mod_cast hl, Nat.cast_nonneg (α := ℝ) D]
    · refine (mul_le_mul hu hv hp zero_le_one).trans ?_
      rw [one_mul]
      have hnd : (n:ℝ) ≤ 2*D := by exact_mod_cast hl
      have hh := exp_le_exp.mpr (show -8*(D:ℝ) ≤ -4*n by linarith)
      linarith [exp_pos (-4*(n:ℝ))]
  have hf : (4:ℝ) ≤ exp 2 := by
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith [exp_one_gt_two]
  rw [pow_succ]
  refine (mul_le_mul he (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by norm_num) hf n) (by norm_num : (0:ℝ) ≤ 4)) (by positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul]
  have hid : exp (-4*(n:ℝ))*exp (n*2) = exp (-2*(n:ℝ)) := by
    rw [← exp_add]; congr 1; ring
  rw [← hid]
  exact le_of_eq (by ring)
end ShiftCoord
