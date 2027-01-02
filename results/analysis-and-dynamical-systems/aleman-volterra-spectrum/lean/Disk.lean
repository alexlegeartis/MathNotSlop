import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Complex Set
namespace AV
lemma disk_iff268 (p : ℝ) (hp : 0 < p) (z : ℂ) (hz : z ≠ 0) :
    1 ≤ p * (1/z).re ↔ ‖z - (p:ℂ)/2‖ ≤ p/2 := by
  have h := Complex.normSq_pos.mpr hz
  rw [one_div,Complex.inv_re,← mul_div_assoc,le_div_iff₀ h,one_mul,
    ← sq_le_sq₀ (norm_nonneg _) (by linarith : 0 ≤ p/2),← Complex.normSq_eq_norm_sq]
  rw [show (p:ℂ)/2 = ((p/2:ℝ):ℂ) by simp]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
    Complex.ofReal_im,sub_zero]
  constructor <;> intro H <;> linarith only [H]
lemma spectrum268 {p : ℝ} (hp : 0 < p) (S : Set ℂ) (zero : 0 ∈ S)
    (res : ∀ z : ℂ, z ≠ 0 → (z ∉ S ↔ p * (1/z).re < 1)) :
    S = Metric.closedBall ((p:ℂ)/2) (p/2) := by
  ext z
  rw [Metric.mem_closedBall,dist_eq_norm]
  by_cases h : z = 0
  · subst z
    simp [zero,norm_div,abs_of_pos hp]
  rw [← disk_iff268 p hp z h,← not_lt,← res z h,not_not]
end AV
