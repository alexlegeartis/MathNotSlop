import MixLaw
import Mathlib.Tactic
namespace Qi
open MeasureTheory Set Filter
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {Y : Ω → ℝ} {M : ℝ}
lemma support_of_zero (kh : KhintchineInput) (hf : Full Y μ) (hn : μ ≠ 0) (hY : Measurable Y)
    (hM : 0≤M) (hbd : ∀ᵐ u ∂μ, Y u∈Icc 0 M)
    (hc : ConcaveOn ℝ (Ici 0) (cdf Y μ)) (hz : skew Y μ 0 = 0) :
    ∀ᵐ u ∂μ, Y u ≤ 2 * mean Y μ 0 := by
  obtain ⟨η,hη,hB,H,e⟩ := tilt_mix kh hf hn hY hM hbd hc 0 le_rfl
  simp only [neg_zero] at H e
  letI : IsProbabilityMeasure η := hη
  have h0 : ∀ᵐ r ∂η, 0≤r := hB.mono fun r hr=>hr.1
  have h1 := integrable_scale_pow hM hB 1
  have h2 := integrable_scale_pow hM hB 2
  have h3 := integrable_scale_pow hM hB 3
  have E1 : (∫ r, r ∂η) = 2*mean Y μ 0 := by
    have E := H 1
    norm_num [mean] at E ⊢
    exact E
  have hm : 0 ≤ mean Y μ 0 := by linarith [integral_nonneg_of_ae h0]
  have he : ∀ᵐ r ∂η, r = 2*mean Y μ 0 :=
    QiScalar.mixture_eq (μ:=η) (fun r:ℝ=>r) h0 (by simpa using h1) h2 h3 E1
      (r2:=rat Y μ 2 0) (r3:=rat Y μ 3 0)
      (by have E := H 2; norm_num at E; exact E) (by have E := H 3; norm_num at E; exact E) hm hz
  have hU : ∀ᵐ t ∂U01, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hh : ∀ᵐ v ∂U01.prod η, v.1*v.2 ≤ 2*mean Y μ 0 := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hU,
      measurePreserving_snd.quasiMeasurePreserving.ae he] with v hv hve
    change v.2 = _ at hve
    rw [hve]; exact mul_le_of_le_one_left (by positivity) hv.2
  have ac : μ ≪ tilt Y μ 0 := absolutelyContinuous_tilted (by simp)
  apply ac.ae_le
  have ht : ∀ᵐ r ∂Measure.map Y (tilt Y μ 0), r ∈ Iic (2 * mean Y μ 0) := by
    rw [← e]
    exact (ae_map_iff (measurable_fst.mul measurable_snd).aemeasurable measurableSet_Iic).mpr hh
  exact (ae_map_iff hY.aemeasurable measurableSet_Iic).mp ht
end Qi
