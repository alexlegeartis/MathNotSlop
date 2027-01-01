import Normalize
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Steinwart
namespace Example
noncomputable section

def μ : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure μ where
  measure_univ := by simp [μ, Real.volume_Icc]

def g (x : ℝ) : ℝ := if x < 1/2 then -1 else 1

def h (r x : ℝ) : ℝ := g x - r - if x < r then 1 else 0

theorem h_meas (r : ℝ) : Measurable (h r) := by
  unfold h g
  have hg : Measurable (fun x : ℝ => if x < 1/2 then (-1:ℝ) else 1) :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const
  have hi : Measurable (fun x : ℝ => if x < r then (1:ℝ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const
  exact (hg.sub measurable_const).sub hi

theorem h_bound (r x : ℝ) : ‖h r x‖ ≤ 2 + |r| := by
  unfold h g
  by_cases h₁ : x < 1/2 <;> by_cases h₂ : x < r <;>
    simp only [h₁, h₂, if_true, if_false, Real.norm_eq_abs, abs_le] <;>
    constructor <;> linarith [le_abs_self r, neg_le_abs r]

theorem h_mem (r : ℝ) : MemLp (h r) ∞ μ :=
  memLp_top_of_bound (h_meas r).aestronglyMeasurable _ (Eventually.of_forall (h_bound r))

def H (r : ℝ) : Lp ℝ ∞ μ := (h_mem r).toLp (h r)

theorem H_ae (r : ℝ) : ⇑(H r) =ᵐ[μ] h r := (h_mem r).coeFn_toLp

def Z (r : ℝ) : Lp ℝ ∞ μ := ‖H r‖⁻¹ • H r

theorem Z_ae (r : ℝ) : ⇑(Z r) =ᵐ[μ] fun x => ‖H r‖⁻¹ * h r x := by
  filter_upwards [Lp.coeFn_smul ‖H r‖⁻¹ (H r), H_ae r] with x hx hx'
  simp [Z, hx, hx']

theorem ae_norm_Linf {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (f : Lp ℝ ∞ ν) : ∀ᵐ x ∂ν, ‖f x‖ ≤ ‖f‖ := by
  have H := ae_le_eLpNormEssSup (f := (f : α → ℝ)) (μ := ν)
  rw [← eLpNorm_exponent_top] at H
  filter_upwards [H] with x hx
  rw [Lp.norm_def, ← ENNReal.ofReal_le_iff_le_toReal (Lp.eLpNorm_ne_top f)]
  simpa only [ofReal_norm] using hx

theorem μ_interval_pos {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    μ (Ioo a b) ≠ 0 := by
  have hsub : Ioo a b ⊆ Icc (0:ℝ) 1 := fun x hx => ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
  rw [μ, Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub, Real.volume_Ioo]
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'

theorem norm_lower_of_interval (f : Lp ℝ ∞ μ) (k a b : ℝ)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (hval : ∀ᵐ x ∂μ, x ∈ Ioo a b → k ≤ ‖f x‖) : k ≤ ‖f‖ := by
  by_contra! hlt
  have he : ∀ᵐ x ∂μ, x ∉ Ioo a b := by
    filter_upwards [ae_norm_Linf f, hval] with x hx hx'
    intro hi
    exact (not_le_of_gt hlt) ((hx' hi).trans hx)
  rw [ae_iff] at he
  simp only [not_not, setOf_mem_eq] at he
  exact μ_interval_pos ha hb hab he

theorem H_norm_pos {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) :
    ‖H r‖ = 2+r := by
  apply le_antisymm
  · have hh : ∀ᵐ x ∂μ, ‖H r x‖ ≤ 2+r := by
      filter_upwards [H_ae r] with x hx
      rw [hx]
      simpa [abs_of_pos hr] using h_bound r x
    have hu := Lp.norm_le_of_ae_bound (show 0 ≤ 2+r by linarith) hh
    simpa using hu
  · refine norm_lower_of_interval (H r) (2+r) 0 r le_rfl (by linarith) hr ?_
    filter_upwards [H_ae r] with x hx hxi
    rw [hx]
    have ht : x < 1/2 := hxi.2.trans hr'
    unfold h g
    rw [if_pos ht, if_pos hxi.2, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith

theorem H_norm_zero : ‖H 0‖ = 1 := by
  apply le_antisymm
  · have hh : ∀ᵐ x ∂μ, ‖H 0 x‖ ≤ 1 := by
      filter_upwards [H_ae 0, (ae_restrict_mem measurableSet_Icc :
          ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)] with x hx hi
      rw [hx]
      unfold h g
      rw [if_neg (not_lt_of_ge hi.1)]
      by_cases ht : x < 1/2
      · rw [if_pos ht]; norm_num
      · rw [if_neg ht]; norm_num
    have hu := Lp.norm_le_of_ae_bound (show 0 ≤ (1:ℝ) by norm_num) hh
    simpa using hu
  · refine norm_lower_of_interval (H 0) 1 0 (1/2) le_rfl (by norm_num) (by norm_num) ?_
    filter_upwards [H_ae 0] with x hx hi
    rw [hx]
    unfold h g
    rw [if_pos hi.2, if_neg (not_lt_of_ge hi.1.le)]
    norm_num

theorem Z_separation {r s : ℝ} (hr : 0 < r) (hrs : r < s) (hs : s < 1/2) :
    2/5 < ‖Z s - Z r‖ := by
  have hnr := H_norm_pos hr (hrs.trans hs)
  have hns := H_norm_pos (hr.trans hrs) hs
  have hb : ∀ᵐ x ∂μ, x ∈ Ioo r s → (2+r)⁻¹ ≤ ‖(Z s-Z r) x‖ := by
    filter_upwards [Lp.coeFn_sub (Z s) (Z r), Z_ae s, Z_ae r] with x hsub hz₁ hz₂ hi
    have hx : x < 1/2 := hi.2.trans hs
    have hnot : ¬ x < r := not_lt_of_ge hi.1.le
    simp only [Pi.sub_apply] at hsub
    rw [hsub, hz₁, hz₂, hns, hnr]
    unfold h g
    rw [if_pos hx, if_pos hi.2, if_neg hnot, sub_zero, Real.norm_eq_abs]
    have heq : (2+s)⁻¹ * (-1-s-1) - (2+r)⁻¹ * (-1-r) = -(2+r)⁻¹ := by
      field_simp [show (2+s) ≠ 0 by linarith, show (2+r) ≠ 0 by linarith]
      ring
    rw [heq, abs_neg, abs_of_nonneg (by positivity)]
  have hn := norm_lower_of_interval (Z s-Z r) ((2+r)⁻¹) r s hr.le (by linarith) hrs hb
  apply lt_of_lt_of_le _ hn
  rw [inv_eq_one_div, lt_div_iff₀ (by linarith : 0 < 2+r)]
  nlinarith [hrs.trans hs]

end
end Example
end Steinwart
