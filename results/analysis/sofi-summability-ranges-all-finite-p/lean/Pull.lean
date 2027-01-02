import Cotype
import Base
namespace Sofi
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma pullback (T : E →L[ℝ] F) (K : ℝ) (hK : 0 < K)
    (hl : ∀ x, ‖x‖ ≤ K * ‖T x‖) (hf : SignTwo F) : SignTwo E := by
  obtain ⟨C,hC,h⟩ := hf
  have hp : 0 < ‖T‖ + 1 := by positivity
  refine ⟨K^2*C*(‖T‖+1)^2,by positivity,?_⟩
  intro d f
  obtain ⟨σ,hs,H⟩ := h d (fun i => T (f i))
  refine ⟨σ,hs,?_⟩
  let x := ∑ i, σ i • f i
  have hx : ‖T x‖ ≤ (‖T‖+1)*‖x‖ :=
    (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have e : ∑ i, σ i • T (f i) = T x := by simp [x,map_sum]
  rw [e] at H
  calc
    _ ≤ ∑ i, (K * ‖T (f i)‖)^2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hl _) 2
    _ = K^2 * ∑ i, ‖T (f i)‖^2 := by simp only [mul_pow,Finset.mul_sum]
    _ ≤ K^2 * (C * ‖T x‖^2) := mul_le_mul_of_nonneg_left H (sq_nonneg _)
    _ ≤ K^2 * (C * ((‖T‖+1)*‖x‖)^2) := by gcongr
    _ = K^2*C*(‖T‖+1)^2 * ‖x‖^2 := by ring
end Sofi
