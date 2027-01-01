import Supports
import Dir
namespace CubeFacet
lemma apex_kernel {A : Fin 7 → V} {b : Fin 7 → ℝ} {q : V} {z : H4}
    (hq : Vertex A b q) (hoff : Eval (A 0) q ≠ b 0)
    (hf : Slack A b 0 z = 0)
    (h : ∀ i ∈ active A b q, Slack A b i z = 0) : z = 0 := by
  have E := vertex_dir hq (tail4 z - z 0 • q) (by
    intro i hi
    have H := h i (mem_active.mpr hi)
    change b i * z 0 - Eval (A i) (tail4 z) = 0 at H
    rw [eval_sub,eval_smul,hi]
    linarith)
  have T := sub_eq_zero.mp E
  change b 0 * z 0 - Eval (A 0) (tail4 z) = 0 at hf
  rw [T,eval_smul] at hf
  have hz : z 0 = 0 := by
    apply (mul_eq_zero.mp (show (Eval (A 0) q - b 0) * z 0 = 0 by linarith)).resolve_left
    exact sub_ne_zero.mpr hoff
  rw [hz,zero_smul] at T
  funext i
  exact Fin.cases (motive := fun j => z j = (0 : H4) j) hz (fun j => congrFun T j) i
end CubeFacet
