import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Complex.Basic
open NormedSpace
namespace HelsonAux
variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
theorem ref_transfer (hr : Function.Surjective (inclusionInDoubleDual ℂ Y))
    (e : Y ≃L[ℂ] Z) : Function.Surjective (inclusionInDoubleDual ℂ Z) := by
  intro F
  let P : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Z :=
    (ContinuousLinearMap.compL ℂ Z Y ℂ).flip e.symm.toContinuousLinearMap
  obtain ⟨y,hy⟩ := hr (F.comp P)
  refine ⟨e y, ?_⟩
  apply ContinuousLinearMap.ext
  intro g
  have h := congrArg (fun b : StrongDual ℂ (StrongDual ℂ Y) => b (g.comp e.toContinuousLinearMap)) hy
  change g (e y) = F (P (g.comp e.toContinuousLinearMap)) at h
  have he : P (g.comp e.toContinuousLinearMap) = g := by
    apply ContinuousLinearMap.ext
    intro z
    change g (e (e.symm z)) = g z
    rw [e.apply_symm_apply]
  rw [he] at h
  exact h
theorem ref_dual (hr : Function.Surjective (inclusionInDoubleDual ℂ Y)) :
    Function.Surjective (inclusionInDoubleDual ℂ (StrongDual ℂ Y)) := by
  intro F
  refine ⟨F.comp (inclusionInDoubleDual ℂ Y), ?_⟩
  apply ContinuousLinearMap.ext
  intro G
  obtain ⟨y,rfl⟩ := hr G
  rfl
end HelsonAux
