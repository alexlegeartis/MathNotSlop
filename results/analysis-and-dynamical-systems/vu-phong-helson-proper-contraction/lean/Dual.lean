import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Complex.Basic
open Filter Topology Set NormedSpace
namespace Helson
noncomputable section
set_option maxHeartbeats 200000
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
def dual (A : Y →L[ℂ] Y) : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y := (ContinuousLinearMap.compL ℂ Y Y ℂ).flip A
@[simp] lemma dual_apply (A : Y →L[ℂ] Y) (f : StrongDual ℂ Y) (y : Y) : dual A f y=f (A y) := rfl
lemma dual_bound (A : Y →L[ℂ] Y) {C : ℝ} (hC : 0≤C) (h : ∀ y, ‖A y‖≤C*‖y‖) (f : StrongDual ℂ Y) : ‖dual A f‖≤C*‖f‖ := by
  apply (dual A f).opNorm_le_bound (mul_nonneg hC (norm_nonneg _))
  intro y
  calc
    ‖dual A f y‖ = ‖f (A y)‖ := rfl
    _ ≤ ‖f‖*‖A y‖ := f.le_opNorm _
    _ ≤ ‖f‖*(C*‖y‖) := mul_le_mul_of_nonneg_left (h y) (norm_nonneg _)
    _ = _ := by ring
end
end Helson
