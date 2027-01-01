import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Complex.Basic
open NormedSpace
namespace HelsonAux
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
lemma bidual_strict (hr : Function.Surjective (inclusionInDoubleDual ℂ Y))
    (U : Y →L[ℂ] Y) (hu : ∀ y : Y, y ≠ 0 → ‖U y‖ < ‖y‖)
    (B : StrongDual ℂ (StrongDual ℂ Y) →L[ℂ] StrongDual ℂ (StrongDual ℂ Y))
    (hb : ∀ F g, B F g = F (g.comp U))
    (F : StrongDual ℂ (StrongDual ℂ Y)) (hf : F ≠ 0) : ‖B F‖ < ‖F‖ := by
  obtain ⟨y,rfl⟩ := hr F
  have hy : y ≠ 0 := by intro h; exact hf (by rw [h,map_zero])
  have he : B (inclusionInDoubleDual ℂ Y y) = inclusionInDoubleDual ℂ Y (U y) := by
    apply ContinuousLinearMap.ext
    intro g
    rw [hb]
    rfl
  rw [he]
  change ‖inclusionInDoubleDualLi ℂ (U y)‖ < ‖inclusionInDoubleDualLi ℂ y‖
  rw [LinearIsometry.norm_map,LinearIsometry.norm_map]
  exact hu y hy
end HelsonAux
