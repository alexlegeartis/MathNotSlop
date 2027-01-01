import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Tactic.Abel
open Set
open scoped NNReal
namespace Fair
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]
theorem stable (g : E → E) {K : ℝ≥0} (hg : LipschitzWith K g) (hk : K < 1) :
    ∃ h : E ≃ₜ E, (∀ x, h x = x + g x) ∧
      ∀ A B : Set E, h '' (A ∩ B) = h '' A ∩ h '' B := by
  let f := fun x => x + g x
  let e := ContinuousLinearEquiv.refl ℝ E
  have H : ApproximatesLinearOn f (e : E →L[ℝ] E) univ K := by
    intro x _ y _
    change ‖x + g x - (y + g y) - (x-y)‖ ≤ _
    rw [show x + g x - (y + g y) - (x-y) = g x - g y by abel]
    simpa only [dist_eq_norm] using hg.dist_le_mul x y
  have small : K < ‖(e.symm : E →L[ℝ] E)‖₊⁻¹ := by
    change K < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
    rwa [ContinuousLinearMap.nnnorm_id,inv_one]
  let h := ApproximatesLinearOn.toHomeomorph (f':=e) f H (Or.inr small)
  exact ⟨h,fun _ => rfl,fun _ _ => Set.image_inter h.injective⟩
end Fair
