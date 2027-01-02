import Core
import Mathlib.Probability.Moments.Tilted
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
namespace Qi
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
variable {Ω : Type*} [MeasurableSpace Ω]
noncomputable def cdf (Y : Ω→ℝ) (μ : Measure Ω) (r : ℝ) : ℝ :=
  μ.real (Y ⁻¹' Iic r)
noncomputable def tilt (Y : Ω→ℝ) (μ : Measure Ω) (t : ℝ) : Measure Ω :=
  μ.tilted (t * Y ·)
variable {Y : Ω→ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
lemma cdf_gap (hY : Measurable Y) {a b : ℝ} (hab : a≤b) :
    cdf Y μ b - cdf Y μ a = μ.real (Y ⁻¹' Ioc a b) := by
  have E : Y ⁻¹' Ioc a b = Y ⁻¹' Iic b \ Y ⁻¹' Iic a := by
    ext u; simp only [mem_preimage,mem_Ioc,mem_Iic,Set.mem_sdiff,not_le]; tauto
  rw [E]
  unfold cdf
  symm
  exact measureReal_sdiff (μ:=μ) (s₂:=Y ⁻¹' Iic a) (s₁:=Y ⁻¹' Iic b)
    (fun u hu => (show Y u ≤ a from hu).trans hab) (measurableSet_Iic.preimage hY)
lemma tilt_prob (hf : Full Y μ) (hn : μ ≠ 0) (t : ℝ) :
    IsProbabilityMeasure (tilt Y μ t) := by
  letI : NeZero μ := ⟨hn⟩
  exact isProbabilityMeasure_tilted (integrable_of_mem_integrableExpSet (interior_subset (hf t)))
lemma tilt_ac (t : ℝ) : tilt Y μ t ≪ μ := tilted_absolutelyContinuous _ _
lemma tilt_gap (hf : Full Y μ) (hn : μ≠0) (hY : Measurable Y) (t a b : ℝ) :
    (tilt Y μ t).real (Y ⁻¹' Ioc a b) =
    (∫ u in Y ⁻¹' Ioc a b, Real.exp (t*Y u) ∂μ) / mom Y μ 0 t := by
  have hp := mom_pos hf hn t
  have H := tilted_mul_apply_eq_ofReal_integral_mgf' (μ:=μ) (X:=Y) (t:=t)
    (measurableSet_Ioc.preimage hY : MeasurableSet (Y ⁻¹' Ioc a b))
  unfold tilt Measure.real
  rw [H,←mom_zero (z:=Y) (μ:=μ),integral_div]
  rw [ENNReal.toReal_ofReal (div_nonneg (integral_nonneg (fun _=>Real.exp_nonneg _)) hp.le)]
lemma int_lower (hf : Full Y μ) (hY : Measurable Y) {t : ℝ} (ht:0≤t) (a b : ℝ) :
    Real.exp (-t*b)*μ.real (Y ⁻¹' Ioc a b) ≤ ∫u in Y ⁻¹' Ioc a b, Real.exp (-t*Y u) ∂μ := by
  have hi := integrable_of_mem_integrableExpSet (interior_subset (hf (-t)))
  have H := setIntegral_mono_on (μ:=μ) (s:=Y ⁻¹' Ioc a b) (f:=fun _ => Real.exp (-t*b))
    (g:=fun u=>Real.exp (-t*Y u)) (integrable_const _).integrableOn hi.integrableOn
    (measurableSet_Ioc.preimage hY) (fun u hu => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (show Y u ≤ b from hu.2) (neg_nonpos.mpr ht)))
  simpa only [setIntegral_const,smul_eq_mul,mul_comm] using H
lemma int_upper (hf : Full Y μ) (hY : Measurable Y) {t : ℝ} (ht:0≤t) (a b : ℝ) :
    (∫u in Y ⁻¹' Ioc a b, Real.exp (-t*Y u) ∂μ) ≤ Real.exp (-t*a)*μ.real (Y ⁻¹' Ioc a b) := by
  have hi := integrable_of_mem_integrableExpSet (interior_subset (hf (-t)))
  have H := setIntegral_mono_on (μ:=μ) (s:=Y ⁻¹' Ioc a b) (f:=fun u=>Real.exp (-t*Y u))
    (g:=fun _ => Real.exp (-t*a)) hi.integrableOn (integrable_const _).integrableOn
    (measurableSet_Ioc.preimage hY) (fun u hu => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (show a ≤ Y u from hu.1.le) (neg_nonpos.mpr ht)))
  simpa only [setIntegral_const,smul_eq_mul,mul_comm] using H
lemma tilt_concave (hf : Full Y μ) (hn : μ≠0) (hY : Measurable Y)
    (hC : ConcaveOn ℝ (Ici 0) (cdf Y μ)) {t : ℝ} (ht : 0≤t) :
    ConcaveOn ℝ (Ici 0) (cdf Y (tilt Y μ (-t))) := by
  letI : IsProbabilityMeasure (tilt Y μ (-t)) := tilt_prob hf hn (-t)
  refine concaveOn_iff_slope_anti_adjacent.mpr ⟨convex_Ici _,?_⟩
  intro a b c ha hc hab hbc
  have H := hC.slope_anti_adjacent ha hc hab hbc
  rw [cdf_gap hY hbc.le,cdf_gap hY hab.le] at H ⊢
  let L := mom Y μ 0 (-t)
  have hL : 0<L := mom_pos hf hn _
  have hab' : 0<b-a := sub_pos.mpr hab
  have hbc' : 0<c-b := sub_pos.mpr hbc
  rw [tilt_gap hf hn hY,tilt_gap hf hn hY]
  calc (∫u in Y ⁻¹' Ioc b c, Real.exp (-t*Y u) ∂μ) / L / (c-b)
      ≤ (Real.exp (-t*b)*μ.real (Y ⁻¹' Ioc b c)) / L / (c-b) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (int_upper hf hY ht b c) hL.le) hbc'.le
    _ = (Real.exp (-t*b)/L)*(μ.real (Y ⁻¹' Ioc b c)/(c-b)) := by ring
    _ ≤ (Real.exp (-t*b)/L)*(μ.real (Y ⁻¹' Ioc a b)/(b-a)) :=
      mul_le_mul_of_nonneg_left H (div_nonneg (Real.exp_nonneg _) hL.le)
    _ = (Real.exp (-t*b)*μ.real (Y ⁻¹' Ioc a b))/L/(b-a) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (int_lower hf hY ht a b) hL.le) hab'.le
lemma tilt_moment (t:ℝ) (k:ℕ) :
    ∫u, Y u^k ∂tilt Y μ t = rat Y μ k t := by
  rw [tilt,integral_tilted_mul_eq_mgf,←mom_zero (z:=Y) (μ:=μ),rat]
  change _ = (∫ u, Y u ^ k * Real.exp (t*Y u) ∂μ) / mom Y μ 0 t
  rw [←integral_div]
  apply integral_congr_ae
  refine Eventually.of_forall fun u=>?_
  simp only [smul_eq_mul]; ring
end Qi
