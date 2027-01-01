import MeasureBase
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
open MeasureTheory Set Filter
namespace JacobiQuad
noncomputable section
def origD (A B x : ℝ) := (1-x)^(A-1)*(1+x)^(B-1)
def origMu (A B : ℝ) := (volume.restrict (Ioo (-1:ℝ) 1)).withDensity
  (fun x => ENNReal.ofReal (origD A B x))

lemma affine_aux (g : ℝ → ℝ) :
    (∫ x in Ioo (-1:ℝ) 1, g x) = 2 * ∫ t in Ioo (0:ℝ) 1, g (1-2*t) := by
  have e := intervalIntegral.smul_integral_comp_sub_mul (a := 0) (b := 1) g 2 1
  rw [show (1:ℝ)-2*1 = -1 by norm_num, show (1:ℝ)-2*0 = 1 by norm_num,
    intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, smul_eq_mul] at e
  exact e.symm

lemma orig_integral (A B : ℝ) (f : ℝ → ℝ) :
    (∫ x, f ((1-x)/2) ∂origMu A B) =
      (2:ℝ)^(A+B-1) * ∫ t, f t ∂mu A B := by
  have hm : Measurable (origD A B) := by unfold origD; fun_prop
  unfold origMu mu vol01
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (dens_meas A B).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    affine_aux, ← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have ht' : 0 < 1-t := sub_pos.mpr ht.2
  have he : origD A B (1-2*t) = 2^(A-1) * 2^(B-1) * dens A B t := by
    unfold origD dens
    rw [show 1-(1-2*t)=2*t by ring, show 1+(1-2*t)=2*(1-t) by ring,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht.1.le,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht'.le]
    ring
  have hd := dens_pos A B ht
  dsimp only
  rw [show (1-(1-2*t))/2=t by ring, he, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal hd.le, smul_eq_mul, smul_eq_mul,
    show A+B-1=(A-1)+(B-1)+1 by ring,
    Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_one,
    Real.rpow_add (by norm_num : (0:ℝ)<2)]
  ring
end
end JacobiQuad
