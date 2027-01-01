import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Set Filter Topology
namespace AK
noncomputable section

def rate (J : ℝ → ℝ) (a : ℝ) := a * J (1/a)
structure RateData (c : ℝ) (J : ℝ → ℝ) : Prop where
  pos : 0 < c
  cont : ContinuousOn J (Ici 0)
  convex : ConvexOn ℝ (Ici 0) J
  zero : J (1/c) = 0
  above : ∀ z, 1/c < z → 0 < J z

variable {c : ℝ} {J : ℝ → ℝ}
lemma RateData.at_c (h : RateData c J) : rate J c = 0 := by
  rw [rate,h.zero,mul_zero]

lemma RateData.continuous (h : RateData c J) : ContinuousOn (rate J) (Ioi 0) := by
  have ht : ContinuousOn (fun a : ℝ => 1/a) (Ioi 0) :=
    continuousOn_const.div continuousOn_id (fun _ ha => ne_of_gt ha)
  exact continuousOn_id.mul (h.cont.comp ht (fun a ha => (show (1/a:ℝ) ∈ Ici 0 from one_div_nonneg.mpr (le_of_lt (show 0<a from ha)))))

lemma RateData.anti (h : RateData c J) : StrictAntiOn (rate J) (Ioo 0 c) := by
  intro a ha b hb hab
  have A : 0 < a := ha.1
  have B : 0 < b := hb.1
  have C := h.pos
  have bc : b < c := hb.2
  have xy := one_div_lt_one_div_of_lt B bc
  have yz := one_div_lt_one_div_of_lt A hab
  have H := h.convex.slope_mono_adjacent
    (show 1/c ∈ Ici (0:ℝ) from (one_div_pos.mpr C).le)
    (show 1/a ∈ Ici (0:ℝ) from (one_div_pos.mpr A).le) xy yz
  rw [h.zero,sub_zero,div_le_div_iff₀ (sub_pos.mpr xy) (sub_pos.mpr yz)] at H
  have step : b * J (1/b) * (c-a) ≤ a * J (1/a) * (c-b) := by
    field_simp at H
    linarith only [H]
  have hp := mul_pos B (h.above _ xy)
  exact lt_of_mul_lt_mul_right
    ((mul_lt_mul_of_pos_left (show c-b < c-a by linarith) hp).trans_le step)
    (sub_pos.mpr bc).le

lemma RateData.root (h : RateData c J)
    (ht : Tendsto (rate J) (𝓝[>] (0:ℝ)) atTop) {y : ℝ} (hy : 0 < y) :
    ∃! a, a ∈ Ioo 0 c ∧ rate J a = y := by
  have hN : ∀ᶠ b in 𝓝[>] (0:ℝ), b ∈ Ioo 0 c := Ioo_mem_nhdsGT h.pos
  obtain ⟨b,hb,hby⟩ := (hN.and (ht.eventually (eventually_gt_atTop y))).exists
  have hc : ContinuousOn (rate J) (Icc b c) :=
    h.continuous.mono (fun _ hz => lt_of_lt_of_le hb.1 hz.1)
  obtain ⟨a,ha,he⟩ := intermediate_value_Ioo' hb.2.le hc
    (show y ∈ Ioo (rate J c) (rate J b) from ⟨by rw [h.at_c]; exact hy,hby⟩)
  have ham : a ∈ Ioo 0 c := ⟨hb.1.trans ha.1,ha.2⟩
  exact ⟨a,⟨ham,he⟩,fun _ hz => h.anti.injOn hz.1 ham (hz.2.trans he.symm)⟩
end
end AK
