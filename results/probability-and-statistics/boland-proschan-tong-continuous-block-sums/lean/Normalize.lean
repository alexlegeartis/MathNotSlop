import Marginal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Matrix ENNReal
open scoped BigOperators
noncomputable section
namespace BlockSums

def caMap (y : V 2) : V 2 := ![c y,a y]
def caMat : Matrix (Fin 2) (Fin 2) ℝ := !![1/4,1/4;1/4,-1/4]

theorem ca_det : caMat.det = -1/8 := by
  rw [Matrix.det_fin_two]
  change (1/4:ℝ)*(-1/4)-(1/4)*(1/4) = -1/8
  norm_num

theorem caMap_eq : caMap = Matrix.toLin' caMat := by
  funext y
  ext i
  fin_cases i <;> simp [caMap,caMat,c,a,Matrix.toLin'_apply,dotProduct,Fin.sum_univ_two] <;> ring

theorem ca_meas : Measurable caMap := by rw [caMap_eq]; exact (LinearMap.continuous_on_pi _).measurable

theorem ca_map_volume : Measure.map caMap volume = (8:ℝ≥0∞) • volume := by
  rw [caMap_eq,Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [ca_det]; norm_num),ca_det]
  norm_num

def h0 (t : ℝ) : ℝ := area t/128

theorem h0_cont : Continuous h0 := area_cont.div_const 128

theorem h0_integral : (∫ t in (-1:ℝ)..1, h0 t) = 1/16 := by
  have H : (∫ t in (-1:ℝ)..1, h0 t) =
      (∫ t in (-1:ℝ)..0, h0 t)+(∫ t in (0:ℝ)..1, h0 t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (h0_cont.intervalIntegrable _ _) (h0_cont.intervalIntegrable _ _)).symm
  have Hneg : (∫ t in (-1:ℝ)..0, h0 t) =
      ∫ t in (-1:ℝ)..0, (1/32:ℝ) - (1/16)*t - (3/32)*t^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t≤0 := by
      rw [uIcc_of_le (by norm_num : (-1:ℝ)≤0)] at ht
      exact ht.2
    rw [h0,area,abs_of_nonpos ht']
    ring
  have Hpos : (∫ t in (0:ℝ)..1, h0 t) =
      ∫ t in (0:ℝ)..1, (1/32:ℝ) + (1/16)*t - (3/32)*t^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : 0≤t := by
      rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at ht
      exact ht.1
    rw [h0,area,abs_of_nonneg ht']
    ring
  rw [H,Hneg,Hpos]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [intervalIntegral.integral_const_mul,intervalIntegral.integral_const,integral_pow,
    smul_eq_mul]
  norm_num
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_id,integral_id]
  norm_num

def h1 : ℝ → ℝ≥0∞ := (Icc (-1:ℝ) 1).indicator (fun _=>1)
def h2 : ℝ → ℝ≥0∞ := (Icc (-1:ℝ) 1).indicator (fun t=>ENNReal.ofReal (h0 t))

theorem h1_meas : Measurable h1 := measurable_const.indicator measurableSet_Icc
theorem h2_meas : Measurable h2 :=
  (ENNReal.measurable_ofReal.comp h0_cont.measurable).indicator measurableSet_Icc

theorem int_h1 : (∫⁻ t, h1 t)=2 := by
  rw [h1,lintegral_indicator_const measurableSet_Icc,Real.volume_Icc]
  norm_num

theorem int_h2 : (∫⁻ t, h2 t)=ENNReal.ofReal (1/16:ℝ) := by
  rw [h2,lintegral_indicator measurableSet_Icc]
  have hi : IntegrableOn h0 (Icc (-1:ℝ) 1) := h0_cont.continuousOn.integrableOn_Icc
  have hnn : 0≤ᵐ[volume.restrict (Icc (-1:ℝ) 1)] h0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact div_nonneg (area_nonneg (abs_le.mpr ht)) (by norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),
    h0_integral]

def hprod (z : V 2) : ℝ≥0∞ := h1 (z 0)*h2 (z 1)

theorem hprod_meas : Measurable hprod := by
  unfold hprod
  exact (h1_meas.comp (measurable_pi_apply 0)).mul (h2_meas.comp (measurable_pi_apply 1))

theorem g_hprod (y : V 2) :
    ENNReal.ofReal (g y)=hprod (caMap y) := by
  classical
  by_cases hc : |c y|≤1 <;> by_cases ha : |a y|≤1 <;>
    simp [hprod,h1,h2,h0,caMap,g,← abs_le,hc,ha]

theorem int_hprod : (∫⁻ z : V 2,hprod z)=2*ENNReal.ofReal (1/16:ℝ) := by
  have mp := volume_preserving_piFinTwo (fun _=>ℝ)
  have he : (fun z : V 2 => hprod z) =
      (fun z : V 2 => h1 ((MeasurableEquiv.piFinTwo (fun _=>ℝ)) z).1 *
        h2 ((MeasurableEquiv.piFinTwo (fun _=>ℝ)) z).2) := rfl
  rw [he,mp.lintegral_comp (f:=(fun z : ℝ×ℝ=>h1 z.1*h2 z.2))
    ((h1_meas.comp measurable_fst).mul (h2_meas.comp measurable_snd)),
    Measure.volume_eq_prod,lintegral_prod_mul h1_meas.aemeasurable h2_meas.aemeasurable,
    int_h1,int_h2]

theorem g_mass : density g univ=1 := by
  rw [density,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  simp_rw [g_hprod]
  rw [← lintegral_map hprod_meas ca_meas,ca_map_volume,lintegral_smul_measure,int_hprod]
  change (8:ℝ≥0∞)*(2*ENNReal.ofReal (1/16:ℝ))=1
  have h8 : (8:ℝ≥0∞)=ENNReal.ofReal (8:ℝ) := by norm_num
  have h2' : (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) := by norm_num
  rw [h8,h2']
  rw [← ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ)),
      ← ENNReal.ofReal_mul (by norm_num : 0≤(8:ℝ))]
  norm_num

theorem f_mass : density f univ=1 := by
  have h := congrArg (fun μ : Measure (V 2)=>μ univ) pair_sum_density
  rw [Measure.map_apply block_meas MeasurableSet.univ,Set.preimage_univ,g_mass] at h
  exact h

theorem D_volume : volume D=128 := by
  have h := f_mass
  rw [density_f,Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter,smul_eq_mul] at h
  apply (ENNReal.mul_right_inj (a:=ENNReal.ofReal (1/128:ℝ))
    (by norm_num) (by simp)).mp
  have h128 : (128:ℝ≥0∞)=ENNReal.ofReal (128:ℝ) := by norm_num
  rw [h,h128,← ENNReal.ofReal_mul (by norm_num : 0≤(1/128:ℝ))]
  norm_num

theorem f_density : IsDensity f := ⟨f_meas,f_nonneg,f_mass⟩
theorem g_density : IsDensity g := ⟨g_meas,g_nonneg,g_mass⟩
end BlockSums
