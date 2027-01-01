import Banach
import Mathlib.Tactic.Linarith
namespace KMP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma eval_support_le (f : Dual E) (hf : ‖f‖ ≤ 1) (x : E) : f x ≤ ‖x‖ := by
  have b := (f.le_opNorm x).trans (mul_le_mul_of_nonneg_right hf (norm_nonneg x))
  rw [Real.norm_eq_abs,one_mul] at b
  exact (le_abs_self _).trans b

lemma z_support {A : Operator E} (ha : A ∈ Z E) (x : E) (f : Dual E)
    (hf : ‖f‖ ≤ 1) (he : f x = ‖x‖) : f (A x) = 0 := by
  by_cases h : x = 0
  · simp [h]
  have hp := norm_pos_iff.mpr h
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := by
    unfold y; rw [norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have fy : f y = 1 := by
    unfold y
    rw [map_smul,smul_eq_mul,he,inv_mul_cancel₀ hp.ne']
  have fn : ‖f‖ = 1 := le_antisymm hf (by simpa [fy,hy] using f.le_opNorm y)
  have e := (show ∀ u g, Norming E u g → g (A u) = 0 from ha) y f ⟨hy,fn,fy⟩
  unfold y at e
  rw [map_smul,map_smul,smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (inv_ne_zero hp.ne')

lemma split_support {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Dual E) (g : Dual F) (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1)
    (x : E) (y : F) (he : f x + g y = ‖x‖ + ‖y‖) :
    f x = ‖x‖ ∧ g y = ‖y‖ := by
  constructor <;> linarith [eval_support_le f hf x, eval_support_le g hg y]
end KMP
