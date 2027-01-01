import Coordinates
import Domain
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open MeasureTheory Set ENNReal
noncomputable section
namespace BlockSums

theorem pair_sum_density_of_fibers {F : V 4→ℝ} {G : V 2→ℝ}
    (hF : Measurable F)
    (hFiber : ∀ y : V 2,(∫⁻ u : V 2, ENNReal.ofReal (F (coord y u))) =
      ENNReal.ofReal (G y)) :
    Measure.map block (density F) = density G := by
  ext s hs
  rw [Measure.map_apply block_meas hs]
  change (volume.withDensity (fun x=>ENNReal.ofReal (F x))) (block ⁻¹' s) =
    (volume.withDensity (fun y=>ENNReal.ofReal (G y))) s
  rw [withDensity_apply _ (block_meas hs),withDensity_apply _ hs]
  rw [← decode_preserving.setLIntegral_comp_preimage (f:=fun x=>ENNReal.ofReal (F x)) (block_meas hs)
    (ENNReal.measurable_ofReal.comp hF)]
  have he : decode ⁻¹' (block ⁻¹' s) = Prod.fst ⁻¹' s := by
    ext x; simp [block_decode]
  rw [he,← lintegral_indicator (measurable_fst hs),← lintegral_indicator hs]
  rw [Measure.volume_eq_prod,lintegral_prod _ (by
    exact (ENNReal.measurable_ofReal.comp (hF.comp decode_meas)).indicator (measurable_fst hs) |>.aemeasurable)]
  apply lintegral_congr
  intro y
  by_cases hy : y∈s
  · have H : (fun u : V 2 => (Prod.fst ⁻¹' s).indicator
          (fun x => ENNReal.ofReal (F (decode x))) (y,u)) =
        (fun u=>ENNReal.ofReal (F (coord y u))) := by ext u; simp [hy,decode]
    rw [H]
    simpa [hy] using hFiber y
  · simp [hy]


theorem pair_sum_density : Measure.map block (density f) = density g :=
  pair_sum_density_of_fibers f_meas fiber_integral

end BlockSums
