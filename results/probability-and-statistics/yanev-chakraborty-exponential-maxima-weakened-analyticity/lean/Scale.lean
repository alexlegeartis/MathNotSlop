import Core
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
open MeasureTheory Set Filter
namespace Maxima
theorem pull {f g : ℝ → ℝ} {a b d : ℝ} (hd : 0 < d) (hb : d*b ≤ a)
    (h : f =ᵐ[volume.restrict (Icc 0 a)] g) :
    (fun x => f (d*x)) =ᵐ[volume.restrict (Icc 0 b)] (fun x => g (d*x)) := by
  have he : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ Icc 0 a → f y = g y :=
    (ae_restrict_iff' measurableSet_Icc).mp h
  have hp := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hd.ne').ae he
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [hp] with x hx hxb
  exact hx ⟨mul_nonneg hd.le hxb.1, (mul_le_mul_of_nonneg_left hxb.2 hd.le).trans hb⟩
end Maxima
