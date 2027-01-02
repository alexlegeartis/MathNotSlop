import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
noncomputable section
namespace WaterSlope
lemma small {E : Set ℝ} (hc : IsCompact E) (hz : volume E = 0)
    {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < δ ∧ volume (cthickening r E) < ENNReal.ofReal ε := by
  have h := tendsto_measure_cthickening_of_isCompact (μ := volume) hc
  rw [hz] at h
  have t := h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr he))
  have z : ∀ᶠ r : ℝ in 𝓝[>] 0, r < δ ∧ volume (cthickening r E) < ENNReal.ofReal ε :=
    ((gt_mem_nhds hd : ∀ᶠ r : ℝ in 𝓝 0, r < δ).and t).filter_mono nhdsWithin_le_nhds
  exact ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r∈Ioi (0:ℝ) from self_mem_nhdsWithin).and z).exists

def g (U : Set ℝ) := U.indicator (fun _ : ℝ => (1:ℝ))
def h (U : Set ℝ) (x : ℝ) := x + ∫ t in (0:ℝ)..x, g U t
lemma gi {U : Set ℝ} (hu : MeasurableSet U) (x y : ℝ) :
    IntervalIntegrable (g U) volume x y := by
  rw [intervalIntegrable_iff]
  exact (integrableOn_const (measure_Ioc_lt_top.ne)).indicator hu
lemma diff {U : Set ℝ} (hu : MeasurableSet U) {x y : ℝ} (hxy : x ≤ y) :
    h U y - h U x = y - x + volume.real (Ioc x y ∩ U) := by
  have z := intervalIntegral.integral_add_adjacent_intervals (gi hu 0 x) (gi hu x y)
  have h1 : (∫ t in x..y, g U t) = volume.real (Ioc x y ∩ U) := by
    rw [intervalIntegral.integral_of_le hxy]
    unfold g
    rw [setIntegral_indicator hu, setIntegral_const, smul_eq_mul, mul_one]
  unfold h
  linarith
lemma bounds {U : Set ℝ} (hu : MeasurableSet U) {x y : ℝ} (hxy : x ≤ y) :
    y-x ≤ h U y-h U x ∧ h U y-h U x ≤ 2*(y-x) := by
  rw [diff hu hxy]
  have z : volume.real (Ioc x y ∩ U) ≤ volume.real (Ioc x y) :=
    measureReal_mono inter_subset_left measure_Ioc_lt_top.ne
  rw [Real.volume_real_Ioc_of_le hxy] at z
  constructor
  · exact le_add_of_nonneg_right measureReal_nonneg
  · linarith
end WaterSlope
