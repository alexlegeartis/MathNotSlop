import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Complex.Basic
namespace Renorm
noncomputable section
variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] (J : Y →L[ℂ] Z)
def graphL : Y →L[ℂ] WithLp 1 (Y × Z) :=
  (WithLp.prodContinuousLinearEquiv 1 ℂ Y Z).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℂ Y).prod J)
abbrev Space := ↥(graphL J).range
def equiv : Y ≃L[ℂ] Space J := by
  let f : Y →L[ℂ] Space J := (graphL J).codRestrict _ (fun y => ⟨y,rfl⟩)
  let g : Space J →L[ℂ] Y := (WithLp.fstL 1 ℂ Y Z).comp (graphL J).range.subtypeL
  refine ContinuousLinearEquiv.equivOfInverse f g (fun x => rfl) ?_
  rintro ⟨z,y,rfl⟩
  rfl
lemma new_norm (y : Y) : ‖equiv J y‖ = ‖y‖ + ‖J y‖ := by
  change ‖graphL J y‖ = _
  rw [WithLp.prod_norm_eq_of_L1]
  rfl
end
end Renorm
