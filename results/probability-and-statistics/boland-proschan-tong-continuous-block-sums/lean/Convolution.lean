import Normalize
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.LConvolution

open MeasureTheory Set Filter
open scoped ENNReal MeasureTheory
noncomputable section
namespace BlockSums

def BoundedFn {n : ℕ} (u : V n→ℝ) : Prop := ∃ B : ℝ, ∀ x, |u x|≤B
def conv {n : ℕ} (F K : V n→ℝ) (x : V n) : ℝ :=
  ∫ z : V n,F z*K (x-z)

theorem density_lintegral {n : ℕ} {F : V n→ℝ} (h : IsDensity F) :
    (∫⁻ x, ENNReal.ofReal (F x))=1 := by
  simpa [density,withDensity_apply,Measure.restrict_univ] using h.2.2

theorem density_integrable {n : ℕ} {F : V n→ℝ} (h : IsDensity F) : Integrable F := by
  refine ⟨h.1.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall h.2.1)).2 ?_⟩
  rw [density_lintegral h]
  exact ENNReal.one_lt_top

theorem density_integral {n : ℕ} {F : V n→ℝ} (h : IsDensity F) :
    (∫ x, F x)=1 := by
  have H := ofReal_integral_eq_lintegral_ofReal (density_integrable h)
    (Eventually.of_forall h.2.1)
  rw [density_lintegral h] at H
  exact ENNReal.ofReal_eq_one.mp H

theorem conv_integrable_term {n : ℕ} {F K : V n→ℝ}
    (hF : IsDensity F) (hK : Measurable K) (hB : BoundedFn K) (x : V n) :
    Integrable (fun z=>F z*K (x-z)) := by
  obtain ⟨B,hB⟩ := hB
  apply Integrable.mono' ((density_integrable hF).const_mul B)
  · exact (hF.1.mul (hK.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  · filter_upwards with z
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hF.2.1 z)]
    exact (mul_le_mul_of_nonneg_left (hB (x-z)) (hF.2.1 z)).trans_eq (mul_comm _ _)

theorem conv_meas {n : ℕ} {F K : V n→ℝ}
    (hF : Measurable F) (hK : Measurable K) : Measurable (conv F K) := by
  have H : Measurable (fun p : V n × V n => F p.2*K (p.1-p.2)) :=
    (hF.comp measurable_snd).mul (hK.comp (measurable_fst.sub measurable_snd))
  exact H.stronglyMeasurable.integral_prod_right'.measurable

theorem conv_nonneg {n : ℕ} {F K : V n→ℝ}
    (hF : ∀ x,0≤F x) (hK : ∀ x,0≤K x) (x : V n) : 0≤conv F K x :=
  integral_nonneg fun z=>mul_nonneg (hF z) (hK (x-z))

/-- The probability convolution is exactly the real density convolution.
Boundedness of the second factor ensures each actual pointwise integral
exists, so this is not merely an a.e. formal surrogate. -/
theorem density_conv {n : ℕ} {F K : V n→ℝ}
    (hF : IsDensity F) (hK : IsDensity K) (hB : BoundedFn K) :
    density (conv F K) = Measure.conv (density F) (density K) := by
  unfold density
  rw [conv_withDensity_eq_lconvolution (f:=fun x=>ENNReal.ofReal (F x)) (g:=fun x=>ENNReal.ofReal (K x))
    (ENNReal.measurable_ofReal.comp hF.1) (ENNReal.measurable_ofReal.comp hK.1)]
  congr 1
  funext x
  rw [conv,ofReal_integral_eq_lintegral_ofReal (conv_integrable_term hF hK.1 hB x)
    (Eventually.of_forall fun z=>mul_nonneg (hF.2.1 z) (hK.2.1 (x-z))),
    lconvolution_def]
  apply lintegral_congr
  intro z
  rw [ENNReal.ofReal_mul (hF.2.1 z), sub_eq_add_neg,add_comm x (-z)]

theorem conv_density {n : ℕ} {F K : V n→ℝ}
    (hF : IsDensity F) (hK : IsDensity K) (hB : BoundedFn K) :
    IsDensity (conv F K) := by
  refine ⟨conv_meas hF.1 hK.1,conv_nonneg hF.2.1 hK.2.1,?_⟩
  let _ : IsFiniteMeasure (density K) := ⟨by rw [hK.2.2]; exact ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure (density F) := ⟨by rw [hF.2.2]; exact ENNReal.one_lt_top⟩
  rw [density_conv hF hK hB,Measure.conv,Measure.map_apply measurable_add MeasurableSet.univ]
  rw [Set.preimage_univ,← Set.univ_prod_univ,Measure.prod_prod,hF.2.2,hK.2.2,one_mul]
  
theorem conv_positive {n : ℕ} {F K : V n→ℝ}
    (hF : IsDensity F) (hK : IsDensity K) (hB : BoundedFn K)
    (hp : ∀ x,0<K x) (x : V n) : 0<conv F K x := by
  have H : 0<∫ z, F z := by rw [density_integral hF]; norm_num
  have hpos := (integral_pos_iff_support_of_nonneg (fun z=>hF.2.1 z)
    (density_integrable hF)).mp H
  have hS : Function.support (fun z=>F z*K (x-z))=Function.support F := by
    ext z
    simp [Function.mem_support,(hp (x-z)).ne']
  apply (integral_pos_iff_support_of_nonneg
    (fun z=>mul_nonneg (hF.2.1 z) (hK.2.1 (x-z)))
    (conv_integrable_term hF hK.1 hB x)).mpr
  rw [hS]
  exact hpos

theorem block_add (x y : V 4) : block (x+y)=block x+block y := by
  ext i; fin_cases i <;> simp [block] <;> ring

theorem map_block_conv (μ ν : Measure (V 4)) [SFinite μ] [SFinite ν] :
    Measure.map block (Measure.conv μ ν) =
      Measure.conv (Measure.map block μ) (Measure.map block ν) := by
  unfold Measure.conv
  rw [Measure.map_map block_meas measurable_add,
    Measure.map_prod_map μ ν block_meas block_meas,
    Measure.map_map measurable_add (block_meas.prodMap block_meas)]
  congr 1
  funext p
  exact block_add p.1 p.2

end BlockSums
