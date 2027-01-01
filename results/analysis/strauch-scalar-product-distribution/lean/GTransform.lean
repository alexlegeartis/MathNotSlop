import Distribution
import Power

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Strauch
noncomputable section

def cdfK (s : ℕ) (p x : ℝ) (z : Fin s→ℝ) : ℝ :=
  if total s z < x then weight p x * prodPdf s z else 0

theorem cdfK_meas (s : ℕ) (p : ℝ) :
    Measurable (fun z : ℝ × (Fin s→ℝ) => cdfK s p z.1 z.2) := by
  unfold cdfK
  exact Measurable.ite (measurableSet_lt ((total_cont s).measurable.comp measurable_snd) measurable_fst)
    (((show Continuous (weight p) by unfold weight; fun_prop).measurable.comp measurable_fst).mul
      ((prodPdf_meas s).comp measurable_snd)) measurable_const

theorem cdfK_nonneg (s : ℕ) (p x : ℝ) (z : Fin s→ℝ) : 0 ≤ cdfK s p x z := by
  unfold cdfK; split_ifs
  · exact mul_nonneg (Real.exp_pos _).le (prodPdf_nonneg s z)
  · rfl

theorem cdfK_inner_fun (s : ℕ) (p : ℝ) (z : Fin s→ℝ) (hz : prodPdf s z ≠ 0) :
    (fun x => cdfK s p x z) =
       (Ioi (total s z)).indicator (fun x => Real.exp (-p*x) * prodPdf s z) := by
  ext x
  have hh : 0 ≤ total s z := Finset.sum_nonneg fun i _ => (prodPdf_poscoords s z hz i).1.le
  by_cases hx : total s z < x
  · simp [cdfK,hx,weight,max_eq_left (hh.trans hx.le)]
  · simp [cdfK,hx]

theorem cdfK_inner_integrable (s : ℕ) (p : ℝ) (hp : 0 < p) (z : Fin s→ℝ) :
    Integrable (fun x => cdfK s p x z) volume := by
  by_cases hz : prodPdf s z = 0
  · simp [cdfK,hz]
  · rw [cdfK_inner_fun s p z hz]
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioi
    exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hp) (total s z)).mul_const _

theorem cdfK_inner_eq (s : ℕ) (p : ℝ) (hp : 0 < p) (z : Fin s→ℝ) :
    (∫ x, cdfK s p x z) = Real.exp (-p*total s z) * prodPdf s z / p := by
  by_cases hz : prodPdf s z = 0
  · simp [cdfK,hz]
  · rw [cdfK_inner_fun s p z hz,integral_indicator measurableSet_Ioi,integral_mul_const,
      integral_exp_mul_Ioi (neg_neg_of_pos hp)]
    field_simp

theorem cdfK_prod_integrable (s : ℕ) (p : ℝ) (hp : 0 < p) :
    Integrable (fun z : ℝ × (Fin s→ℝ) => cdfK s p z.1 z.2) (volume.prod volume) := by
  apply (integrable_prod_iff' (cdfK_meas s p).aestronglyMeasurable).2
  refine ⟨Eventually.of_forall (cdfK_inner_integrable s p hp),?_⟩
  have heq : (fun z => ∫ x, ‖cdfK s p x z‖) = fun z =>
      Real.exp (-p*total s z) * prodPdf s z / p := by
    funext z
    simp_rw [Real.norm_of_nonneg (cdfK_nonneg s p _ z)]
    exact cdfK_inner_eq s p hp z
  rw [heq]
  apply ((prodPdf_integrable s).div_const p).mono'
  · exact ((Real.measurable_exp.comp (measurable_const.mul (total_cont s).measurable)).mul
      (prodPdf_meas s)).div_const _ |>.aestronglyMeasurable
  · filter_upwards with z
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le (prodPdf_nonneg s z)) hp.le)]
    by_cases hz : prodPdf s z = 0
    · simp [hz]
    · have htot : 0 ≤ total s z := Finset.sum_nonneg fun i _ => (prodPdf_poscoords s z hz i).1.le
      have hh : Real.exp (-p*total s z) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) htot)
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (prodPdf_nonneg s z) hh) hp.le

theorem cdfK_outer_eq (s : ℕ) (p x : ℝ) :
    (∫ z, cdfK s p x z) = weight p x * g s x := by
  rw [g,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  unfold cdfK; split_ifs <;> simp

theorem LT_g_integrable (s : ℕ) (p : ℝ) (hp : 0 < p) :
    Integrable (fun x => weight p x * g s x) volume := by
  have hi := (cdfK_prod_integrable s p hp).integral_prod_left
  simpa only [cdfK_outer_eq] using hi

theorem exp_prodPdf (s : ℕ) (p : ℝ) (z : Fin s→ℝ) :
    Real.exp (-p*total s z) * prodPdf s z = ∏ i, weight p (z i) * pdf (z i) := by
  rw [Finset.prod_mul_distrib]
  by_cases hz : prodPdf s z = 0
  · unfold prodPdf at hz ⊢
    rw [hz,mul_zero,mul_zero]
  · have hh (i : Fin s) : weight p (z i) = Real.exp (-p*z i) := by
      simp [weight,max_eq_left (prodPdf_poscoords s z hz i).1.le]
    simp_rw [hh,← Real.exp_sum,← Finset.mul_sum,total,prodPdf]

theorem LT_g (s : ℕ) (p : ℝ) (hp : 0 < p) :
    LT (g s) p = (LT pdf p)^s/p := by
  unfold LT
  simp_rw [← cdfK_outer_eq s p]
  rw [integral_integral_swap (f:=fun x z => cdfK s p x z) (cdfK_prod_integrable s p hp)]
  simp_rw [cdfK_inner_eq s p hp,exp_prodPdf]
  rw [integral_div]
  simpa using congrArg (fun a : ℝ => a/p) (integral_fintype_prod_volume_eq_pow (ι := Fin s) (fun x : ℝ => weight p x * pdf x))

end
end Strauch
