import CapRotate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
open scoped RealInnerProductSpace
namespace Steiner
theorem arc_target {d : ℕ} (a x : Sphere d) :
    (x:E d) = a ∨ (x:E d) = reflect a a ∨
    ∃ b : E d, ‖b‖ = 1 ∧ ⟪(a:E d),b⟫ = 0 ∧
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ Real.pi ∧ arcVec a b t = x := by
  let c := ⟪(a:E d),(x:E d)⟫
  let z := (x:E d) - c • (a:E d)
  have hc : |c| ≤ 1 := by
    simpa [a.property,x.property] using abs_real_inner_le_norm (a:E d) (x:E d)
  have hz : ⟪(a:E d), z⟫ = 0 := by
    simp [z,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,a.property,c]
  have hsq : ‖z‖^2 = 1-c^2 := by
    rw [← real_inner_self_eq_norm_sq]
    calc
      _ = ⟪(x:E d),z⟫ - c * ⟪(a:E d),z⟫ := by
        change ⟪(x:E d) - c • (a:E d),z⟫ = _; rw [inner_sub_left,real_inner_smul_left]
      _ = _ := by
        rw [hz]
        simp only [z,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,x.property]
        rw [show ⟪(x:E d),(a:E d)⟫ = c by unfold c; exact real_inner_comm _ _]
        unfold c
        ring
  by_cases h : z = 0
  · have he : (x:E d) = c • (a:E d) := sub_eq_zero.mp h
    rw [h,norm_zero] at hsq
    rcases (show c = 1 ∨ c = -1 from by
      by_cases hh : c = 1
      · exact Or.inl hh
      · exact Or.inr (by apply sub_eq_zero.mp; exact (mul_eq_zero.mp
          (show (c - 1)*(c - -1) = 0 by nlinarith)).resolve_left (sub_ne_zero.mpr hh))) with h1|h1
    · left; simpa [h1] using he
    · right; left
      rw [he,h1,reflect_formula,real_inner_self_eq_norm_sq,a.property]
      module
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr h
  let b := ‖z‖⁻¹ • z
  have hb : ‖b‖=1 := by
    dsimp [b]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne']
  refine Or.inr (Or.inr ⟨b,hb, ?_,Real.arccos c,
    Real.arccos_nonneg _,Real.arccos_le_pi _,?_⟩)
  · simp [b,real_inner_smul_right,hz]
  · rw [arcVec,Real.cos_arccos (abs_le.mp hc).1 (abs_le.mp hc).2,Real.sin_arccos,
      ← hsq,Real.sqrt_sq (norm_nonneg _)]
    have he : ‖z‖ • b = z := by dsimp [b]; rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
    rw [he]
    unfold z; abel
end Steiner
