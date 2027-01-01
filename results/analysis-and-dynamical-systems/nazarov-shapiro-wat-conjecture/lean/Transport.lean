import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open MeasureTheory Set Real
open scoped ENNReal
namespace ArcTransport
lemma positive {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {θ : ℝ → ℝ} (hc : Continuous θ) (hm : StrictMonoOn θ (Icc 0 (2*π)))
    (hs : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 2*π →
      θ v - θ u = (v-u)/2 + π * (μ (Ioc u v)).toReal)
    {K : Set ℝ} (hk : IsCompact K) (hsub : K ⊆ Icc 0 (2*π)) (hp : 0 < μ K) :
    0 < volume (θ '' K) := by
  let b := 2*π
  have hb : 0 ≤ b := by unfold b; positivity
  let c := ENNReal.ofReal b
  let ρ : Measure ℝ := volume.restrict (Icc 0 b) + c • μ.restrict (Icc 0 b)
  let ν : Measure ℝ := (2 : ℝ≥0∞) • volume.restrict (Icc (θ 0) (θ b))
  haveI : IsFiniteMeasure ρ := by
    constructor
    unfold ρ
    rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have h0 : (0:ℝ) ∈ Icc 0 b := ⟨le_rfl,hb⟩
  have h1 : b ∈ Icc 0 b := ⟨hb,le_rfl⟩
  have H (v : ℝ) (hv : v ∈ Icc 0 b) :
      volume (Icc 0 v) + c * μ (Icc 0 v) = 2 * volume (Icc (θ 0) (θ v)) := by
    rw [Real.volume_Icc, Real.volume_Icc, sub_zero,
      ← measure_congr (Ioc_ae_eq_Icc (μ := μ) (a := 0) (b := v))]
    have eq : 2*(θ v-θ 0) = v + b * (μ (Ioc 0 v)).toReal := by
      unfold b
      linarith [hs 0 v le_rfl hv.1 hv.2]
    have he := congrArg ENNReal.ofReal eq
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_add hv.1
      (mul_nonneg hb ENNReal.toReal_nonneg), ENNReal.ofReal_mul hb,
      ENNReal.ofReal_toReal (measure_ne_top μ _)] at he
    simpa [c] using he.symm
  have heq : ρ.map θ = ν := by
    apply Measure.ext_of_Iic
    intro t
    rw [Measure.map_apply hc.measurable measurableSet_Iic]
    unfold ρ ν
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul, Measure.restrict_apply (hc.measurable measurableSet_Iic),
      Measure.restrict_apply (hc.measurable measurableSet_Iic),
      Measure.restrict_apply measurableSet_Iic]
    by_cases hl : θ 0 ≤ t
    · by_cases hr : t ≤ θ b
      · obtain ⟨v,hv,rfl⟩ := intermediate_value_Icc hb hc.continuousOn (show t ∈ Icc (θ 0) (θ b) from ⟨hl,hr⟩)
        have hpre : θ ⁻¹' Iic (θ v) ∩ Icc 0 b = Icc 0 v := by
          ext x
          exact ⟨fun h => ⟨h.2.1,(hm.le_iff_le h.2 hv).mp h.1⟩,
            fun h => ⟨hm.monotoneOn ⟨h.1,h.2.trans hv.2⟩ hv h.2,⟨h.1,h.2.trans hv.2⟩⟩⟩
        have hpost : Iic (θ v) ∩ Icc (θ 0) (θ b) = Icc (θ 0) (θ v) := by
          ext x
          exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hr⟩⟩
        rw [hpre,hpost]; exact H v hv
      · have ht := le_of_not_ge hr
        rw [inter_eq_right.mpr (show Icc 0 b ⊆ θ ⁻¹' Iic t from
          fun x hx => (hm.monotoneOn hx h1 hx.2).trans ht),
          inter_eq_right.mpr (show Icc (θ 0) (θ b) ⊆ Iic t from fun x hx => hx.2.trans ht)]
        exact H b h1
    · have hpre : θ ⁻¹' Iic t ∩ Icc 0 b = ∅ := by
        exact eq_empty_iff_forall_notMem.mpr fun x hx => hl ((hm.monotoneOn h0 hx.2 hx.2.1).trans hx.1)
      have hpost : Iic t ∩ Icc (θ 0) (θ b) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun x hx => hl (hx.2.1.trans hx.1)
      simp [hpre,hpost]
  have hρ : 0 < ρ K := by
    unfold ρ
    rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply hk.measurableSet, inter_eq_left.mpr hsub]
    have hμ : 0 < (μ.restrict (Icc 0 b)) K := by
      rw [Measure.restrict_apply hk.measurableSet,inter_eq_left.mpr hsub]; exact hp
    have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by unfold b; positivity)).ne'
    exact (ENNReal.mul_pos hc0 hμ.ne').trans_le le_add_self
  have hi := (hk.image hc).measurableSet
  have ht : 0 < ρ.map θ (θ '' K) := by
    rw [Measure.map_apply hc.measurable hi]
    exact hρ.trans_le (measure_mono (subset_preimage_image θ K))
  rw [heq] at ht
  unfold ν at ht
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hi] at ht
  by_contra! hz
  have hzero := (measure_mono (inter_subset_left (s := θ '' K)
    (t := Icc (θ 0) (θ b)))).trans hz
  rw [nonpos_iff_eq_zero.mp hzero,mul_zero] at ht
  exact lt_irrefl _ ht
end ArcTransport
