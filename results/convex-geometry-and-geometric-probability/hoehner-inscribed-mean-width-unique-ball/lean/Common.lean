import Base
namespace Hoehner
open Module Submodule
open scoped RealInnerProductSpace InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
lemma common_orth (hd : 3 ≤ finrank ℝ E) (u v : E) :
    ∃ e : E, ‖e‖=1 ∧ ⟪u,e⟫_ℝ = 0 ∧ ⟪v,e⟫_ℝ = 0 := by
  classical
  let K := Submodule.span ℝ ({u,v} : Set E)
  have hb : finrank ℝ K ≤ 2 := by
    apply le_trans (finrank_span_le_card ({u,v} : Set E))
    by_cases h : u = v
    · simp [h]
    · simp [h]
  have hd' := K.finrank_add_finrank_orthogonal
  letI : Nontrivial Kᗮ := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨w,hw⟩ : ∃ w : Kᗮ, w ≠ 0 := exists_ne 0
  have hp : 0 < ‖(w:E)‖ := norm_pos_iff.mpr (fun h => hw (Subtype.ext h))
  have h1 := (K.mem_orthogonal (w:E)).mp w.property u (subset_span (by simp))
  have h2 := (K.mem_orthogonal (w:E)).mp w.property v (subset_span (by simp))
  refine ⟨‖(w:E)‖⁻¹ • (w:E), ?_, ?_, ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  · rw [real_inner_smul_right,h1,mul_zero]
  · rw [real_inner_smul_right,h2,mul_zero]
end Hoehner
