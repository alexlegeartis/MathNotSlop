import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Strauch
noncomputable section

def K (g : ℝ → ℝ) (x t : ℝ) : ℝ := if 0 < x ∧ x < t then g t / t else 0
def R (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t : ℝ, K g x t

theorem K_eq_indicator (g : ℝ → ℝ) (t : ℝ) :
    (fun x => K g x t) = (Ioo 0 t).indicator (fun _ => g t / t) := by
  ext x
  simp [K,indicator_apply,mem_Ioo]

theorem K_meas (g : ℝ → ℝ) (hg : Measurable g) :
    Measurable (fun z : ℝ × ℝ => K g z.1 z.2) := by
  unfold K
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_snd)) ((hg.comp measurable_snd).div measurable_snd) measurable_const

theorem K_inner_integrable (g : ℝ → ℝ) (t : ℝ) :
    Integrable (fun x => K g x t) volume := by
  rw [K_eq_indicator]
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioo
  exact integrableOn_const (measure_Ioo_lt_top.ne)

theorem K_abs_integral (g : ℝ → ℝ) (t : ℝ) :
    (∫ x, ‖K g x t‖) = if 0 < t then ‖g t‖ else 0 := by
  have heq : (fun x => ‖K g x t‖) = (Ioo 0 t).indicator (fun _ => ‖g t / t‖) := by
    ext x; by_cases h : 0 < x ∧ x < t <;> simp [K,indicator_apply,mem_Ioo,h]
  rw [heq,integral_indicator measurableSet_Ioo,setIntegral_const,measureReal_def,Real.volume_Ioo,
    ENNReal.toReal_ofReal',sub_zero,smul_eq_mul]
  by_cases ht : 0 < t
  · rw [if_pos ht,max_eq_left ht.le,norm_div,Real.norm_of_nonneg ht.le]
    field_simp
  · rw [if_neg ht,max_eq_right (not_lt.mp ht),zero_mul]

theorem K_integrable (g : ℝ → ℝ) (hg : Measurable g) (hi : Integrable g volume) :
    Integrable (fun z : ℝ×ℝ => K g z.1 z.2) (volume.prod volume) := by
  apply (integrable_prod_iff' (K_meas g hg).aestronglyMeasurable).2
  refine ⟨Eventually.of_forall (K_inner_integrable g),?_⟩
  simp_rw [K_abs_integral]
  have h : (fun t => if 0 < t then ‖g t‖ else 0) = (Ioi 0).indicator (fun t => ‖g t‖) := by
    ext x; simp [indicator_apply]
  rw [h]
  exact hi.norm.indicator measurableSet_Ioi

theorem R_integrable (g : ℝ → ℝ) (hg : Measurable g) (hi : Integrable g volume) :
    Integrable (R g) volume :=
  (K_integrable g hg hi).integral_prod_left

theorem R_measurable (g : ℝ → ℝ) (hg : Measurable g) : Measurable (R g) := by
  exact (K_meas g hg).stronglyMeasurable.integral_prod_right'.measurable

theorem R_zero_nonpos (g : ℝ → ℝ) (x : ℝ) (hx : x ≤ 0) : R g x = 0 := by
  simp [R,K,not_lt.mpr hx]

theorem R_zero_above (g : ℝ → ℝ) (b : ℝ) (hb : ∀ t ≥ b, g t = 0) (x : ℝ) (hx : b ≤ x) :
    R g x = 0 := by
  unfold R
  apply integral_eq_zero_of_ae
  filter_upwards with t
  unfold K
  split_ifs with h
  · simp [hb t (hx.trans h.2.le)]
  · rfl

theorem R_eq_tail (g : ℝ → ℝ) (x b : ℝ) (hx : 0 < x) (hxb : x < b)
    (hb : ∀ t > b, g t = 0) :
    R g x = ∫ t in x..b, g t / t := by
  have heq : (fun t => K g x t) = (Ioc x b).indicator (fun t => g t / t) := by
    ext t
    by_cases h : x < t
    · by_cases htb : t ≤ b
      · simp [K,hx,h,htb,indicator_apply]
      · simp [K,hx,h,htb,indicator_apply,hb t (not_le.mp htb)]
    · simp [K,hx,h,indicator_apply]
  rw [R,heq,integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le hxb.le]

def weight (p x : ℝ) : ℝ := Real.exp (-p * max x 0)
def LT (g : ℝ → ℝ) (p : ℝ) : ℝ := ∫ x, weight p x * g x

theorem weight_le (p x : ℝ) (hp : 0 ≤ p) : weight p x ≤ 1 := by
  unfold weight
  rw [Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) (le_max_right _ _)

theorem wK_integrable (g : ℝ → ℝ) (p : ℝ) (hp : 0 ≤ p)
    (hg : Measurable g) (hi : Integrable g volume) :
    Integrable (fun z : ℝ×ℝ => weight p z.1 * K g z.1 z.2) (volume.prod volume) := by
  apply (K_integrable g hg hi).mono
  · exact ((show Continuous (weight p) by unfold weight; fun_prop).measurable.comp measurable_fst).mul
      (K_meas g hg) |>.aestronglyMeasurable
  · filter_upwards with z
    rw [norm_mul,show ‖weight p z.1‖ = weight p z.1 from Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (weight_le p z.1 hp)

theorem integral_exp_segment (p t : ℝ) (hp : p ≠ 0) (ht : 0 ≤ t) :
    (∫ x in Ioo 0 t, Real.exp (-p*x)) = (1-Real.exp (-p*t))/p := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hp),integral_exp]
  simp [smul_eq_mul]
  ring

theorem LT_R (g : ℝ → ℝ) (p : ℝ) (hp : 0 < p)
    (hg : Measurable g) (hi : Integrable g volume) :
    p * LT (R g) p = ∫ t : ℝ, if 0 < t then (1-Real.exp (-p*t)) * (g t/t) else 0 := by
  have hw := wK_integrable g p hp.le hg hi
  have hs := integral_integral_swap (f := fun x t => weight p x * K g x t) hw
  have hleft : LT (R g) p = ∫ x, ∫ t, weight p x * K g x t := by
    simp_rw [LT,R,integral_const_mul]
  rw [hleft,hs,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have htEq : (fun x => weight p x * K g x t) =
       (Ioo 0 t).indicator (fun x => Real.exp (-p*x) * (g t/t)) := by
    ext x
    by_cases h : 0 < x ∧ x < t
    · simp [K,h,weight,max_eq_left h.1.le,indicator_apply,mem_Ioo]
    · simp [K,h,indicator_apply,mem_Ioo]
  rw [htEq,integral_indicator measurableSet_Ioo,integral_mul_const]
  by_cases ht : 0 < t
  · rw [if_pos ht,integral_exp_segment p t hp.ne' ht.le]
    field_simp
  · rw [if_neg ht,Ioo_eq_empty ht,setIntegral_empty,zero_mul,mul_zero]

end
end Strauch
