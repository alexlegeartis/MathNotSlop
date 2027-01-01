import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Complex.Basic
open NormedSpace
namespace HelsonAux
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
lemma attain_reflexive (hr : Function.Surjective (inclusionInDoubleDual ℂ Y))
    (g : StrongDual ℂ Y) (hg : g ≠ 0) : ∃ y : Y, ‖y‖ = 1 ∧ ‖g y‖ = ‖g‖ := by
  obtain ⟨F,hF,hv⟩ := exists_dual_vector ℂ g (norm_ne_zero_iff.mpr hg)
  obtain ⟨y,rfl⟩ := hr F
  refine ⟨y,?_,?_⟩
  · exact ((inclusionInDoubleDualLi (E:=Y) ℂ).norm_map y).symm.trans hF
  · change g y = (‖g‖ : ℂ) at hv
    rw [hv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
end HelsonAux
