import Tent
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure
open MeasureTheory Set
namespace Tent
noncomputable section
def tentLaw (e : ℝ) : Measure ℝ := Measure.map (Q e) (volume.restrict (Ioo 0 1))
lemma q_meas (e : ℝ) : Measurable (Q e) := by
  unfold Q
  exact (continuous_id.add (continuous_const.mul
    (continuous_id.min (continuous_const.sub continuous_id)))).measurable
lemma tent_ac {e : ℝ} (he : 0 < e) (hs : e ≤ 1/2) : tentLaw e ≪ volume := by
  intro s h
  let t := toMeasurable volume s
  have ht : volume t = 0 := (measure_toMeasurable s).trans h
  apply measure_mono_null (subset_toMeasurable volume s)
  unfold tentLaw
  rw [Measure.map_apply (q_meas e) (measurableSet_toMeasurable _ _)]
  apply measure_mono_null (μ := volume.restrict (Ioo 0 1))
    (t := ((1+e) * ·) ⁻¹' t ∪ ((1-e) * ·) ⁻¹' ((e + ·) ⁻¹' t))
  · intro x hx
    change Q e x ∈ t at hx
    rcases le_total x (1/2) with h1|h1
    · left; change (1+e)*x ∈ t; rwa [← left h1]
    · right; change e+(1-e)*x ∈ t; rwa [← right h1]
  · apply Measure.absolutelyContinuous_of_le Measure.restrict_le_self
    rw [measure_union_null_iff]
    constructor
    · rw [Real.volume_preimage_mul_left (by linarith : 1+e ≠ 0),ht,mul_zero]
    · rw [Real.volume_preimage_mul_left (by linarith : 1-e ≠ 0),
        measure_preimage_add volume e t,ht,mul_zero]
lemma tent_compact {e : ℝ} (he : 0 < e) (hs : e ≤ 1/2) :
    tentLaw e (Icc 0 1)ᶜ = 0 := by
  unfold tentLaw
  rw [Measure.map_apply (q_meas e) measurableSet_Icc.compl,
      Measure.restrict_apply ((q_meas e) measurableSet_Icc.compl)]
  suffices Q e ⁻¹' (Icc 0 1)ᶜ ∩ Ioo 0 1 = ∅ by rw [this,measure_empty]
  apply eq_empty_of_forall_notMem
  rintro x ⟨hx,h0,h1⟩
  apply hx
  change Q e x ∈ Icc (0:ℝ) 1
  unfold Q
  have h := mul_nonneg he.le (le_min h0.le (sub_nonneg.mpr h1.le))
  have k := mul_le_mul_of_nonneg_left (min_le_right x (1-x)) he.le
  constructor <;> nlinarith
end
end Tent
