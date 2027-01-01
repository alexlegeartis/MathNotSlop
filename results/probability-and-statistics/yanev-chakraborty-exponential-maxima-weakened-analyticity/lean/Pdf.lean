import Propagation
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open MeasureTheory Set Filter
open scoped ENNReal Interval
noncomputable section
namespace Maxima

structure Pdf (f : ℝ → ℝ) : Prop where
  integrable : IntegrableOn f (Ici (0:ℝ))
  nonneg : 0 ≤ᵐ[volume.restrict (Ici (0:ℝ))] f
  mass : (∫ x in Ici (0:ℝ), f x)=1

def law (f : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ici (0:ℝ))).withDensity (fun x => ENNReal.ofReal (f x))

theorem law_prob {f : ℝ → ℝ} (hf : Pdf f) : IsProbabilityMeasure (law f) := by
  constructor
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable hf.nonneg,hf.mass,ENNReal.ofReal_one]

theorem pdf_loc {f : ℝ → ℝ} (hf : Pdf f) : LocL1 f :=
  fun _ _ => hf.integrable.mono_set Icc_subset_Ici_self

theorem law_integral {f : ℝ → ℝ} (hf : Pdf f) (g : ℝ → ℝ) :
    (∫ x, g x ∂law f) = ∫ x in Ici (0:ℝ), f x*g x := by
  rw [law,integral_withDensity_eq_integral_toReal_smul₀
    (by exact hf.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal)
    (Eventually.of_forall (fun x=>ENNReal.ofReal_lt_top)) g]
  apply integral_congr_ae
  filter_upwards [hf.nonneg] with x hx
  simp [smul_eq_mul,ENNReal.toReal_ofReal hx]

theorem law_Ici {f : ℝ → ℝ} (hf : Pdf f) : law f (Ici (0:ℝ))=1 := by
  rw [law,withDensity_apply _ measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
    inter_self,← ofReal_integral_eq_lintegral_ofReal hf.integrable hf.nonneg,hf.mass,ENNReal.ofReal_one]

theorem law_cdf {f : ℝ → ℝ} (hf : Pdf f) {z : ℝ} (hz : 0 ≤ z) :
    (law f).real (Iic z) = H f z := by
  have he : Iic z ∩ Ici (0:ℝ) = Icc 0 z := by ext t; simp [and_comm]
  have hi := pdf_loc hf z hz
  have hn := ae_mono (Measure.restrict_mono (Icc_subset_Ici_self : Icc (0:ℝ) z ⊆ Ici 0) le_rfl) hf.nonneg
  have hn' := integral_nonneg_of_ae hn
  rw [measureReal_def,law,withDensity_apply _ measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    he,← ofReal_integral_eq_lintegral_ofReal hi hn,ENNReal.toReal_ofReal hn',
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hz]
  rfl

theorem law_neg {f : ℝ → ℝ} {z : ℝ} (hz : z < 0) :
    law f (Iic z)=0 := by
  have he : Iic z ∩ Ici (0:ℝ) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx; exact (not_le_of_gt hz) (hx.2.trans hx.1)
  rw [law,withDensity_apply _ measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,he]
  simp

theorem normalize_expo {f : ℝ → ℝ} (hf : Pdf f) {p a : ℝ} (hp : 0 < p)
    (he : f =ᵐ[volume.restrict (Ici (0:ℝ))] expo p a) :
    a = -p := by
  have hi : IntegrableOn (expo p a) (Ici (0:ℝ)) := hf.integrable.congr he
  have hm : (∫ x in Ici (0:ℝ), expo p a x)=1 := (integral_congr_ae he).symm.trans hf.mass
  have ha : a < 0 := by
    by_contra! h
    let B := 2/p
    have hB : 0 < B := by dsimp [B]; positivity
    have hn : ∀ t ∈ Icc (0:ℝ) B, p ≤ expo p a t := by
      intro t ht
      unfold expo
      calc
        p = p*1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr (mul_nonneg h ht.1)) hp.le
    have hb : (∫ t in Icc (0:ℝ) B, p) ≤ ∫ t in Icc (0:ℝ) B, expo p a t :=
      setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_ne_top)
        ((expo_cont p a).continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc hn
    have h2 : (∫ t in Icc (0:ℝ) B, p) = 2 := by
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hB.le]
      simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
      dsimp [B]; field_simp
    have h3 := setIntegral_mono_set hi
      (Eventually.of_forall (fun x => (expo_pos hp a x).le))
      (ae_of_all _ (fun x (hx : x∈Icc (0:ℝ) B)=>hx.1))
    rw [h2] at hb
    rw [hm] at h3
    change (∫ t in Icc (0:ℝ) B, expo p a t) ≤ 1 at h3
    have he := hb.trans h3
    norm_num at he
  have hmass : (∫ x in Ici (0:ℝ), expo p a x) = p * (-a)⁻¹ := by
    rw [integral_Ici_eq_integral_Ioi]
    unfold expo
    rw [integral_const_mul,integral_exp_mul_Ioi ha]
    simp; ring
  rw [hm] at hmass
  field_simp [ha.ne] at hmass
  linarith

end Maxima
