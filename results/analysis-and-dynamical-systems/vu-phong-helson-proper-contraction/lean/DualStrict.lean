import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Banach
namespace HelsonAux
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
theorem dual_strict (U : Y →L[ℂ] Y)
    (hu : ∀ y : Y, y ≠ 0 → ‖U y‖ < ‖y‖)
    (ha : ∀ g : Y →L[ℂ] ℂ, g ≠ 0 → ∃ y : Y, ‖y‖ = 1 ∧ ‖g y‖ = ‖g‖)
    (f : Y →L[ℂ] ℂ) (hf : f ≠ 0) : ‖f.comp U‖ < ‖f‖ := by
  by_cases hg : f.comp U = 0
  · rw [hg,norm_zero]
    exact norm_pos_iff.mpr hf
  obtain ⟨y,hy,he⟩ := ha _ hg
  have hn : y ≠ 0 := by intro h; simp [h] at hy
  rw [← he]
  calc
    ‖f.comp U y‖ ≤ ‖f‖ * ‖U y‖ := f.le_opNorm _
    _ < ‖f‖ * ‖y‖ := mul_lt_mul_of_pos_left (hu y hn) (norm_pos_iff.mpr hf)
    _ = ‖f‖ := by rw [hy,mul_one]
end HelsonAux
