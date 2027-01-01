import Kernel
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace StudentMix

-- DLMF 10.32.9 standard K integral (positive real argument).
def BesselK (ν t:ℝ):ℝ := ∫ v in Ioi (0:ℝ), Real.exp (-t*Real.cosh v)*Real.cosh (ν*v)

lemma RInt_standard (ν:ℝ) {t:ℝ} (ht:0<t):
    RInt ν t=Real.exp t*Real.sqrt t*BesselK ν t:=by
  let f:ℝ→ℝ:=fun v=>Real.exp (-t*Real.cosh v)*Real.cosh (ν*v)
  have hroot:0<Real.sqrt t:=Real.sqrt_pos.mpr ht
  have H:∀ y,integrand ν t y=Real.exp t*f ((Real.sqrt t)⁻¹*y):=by
    intro y
    unfold integrand f
    rw [show -t*(Real.cosh (y/Real.sqrt t)-1)=t + -t*Real.cosh (y/Real.sqrt t) by ring,Real.exp_add]
    simp only [div_eq_mul_inv]
    rw [mul_comm y (Real.sqrt t)⁻¹]
    ring
  unfold RInt
  simp_rw [H]
  rw [integral_const_mul,integral_comp_mul_left_Ioi f 0 (inv_pos.mpr hroot)]
  simp [BesselK,f,smul_eq_mul]
  ring

theorem k_standard {ν t:ℝ} (hν:0<ν) (ht:0<t):
    k ν t=(2:ℝ)^(1-ν)/Real.Gamma ν*t^ν*BesselK ν t:=by
  rw [k_posarg ht,own,coef_eq hν,RInt_standard ν ht]
  have HE:Real.exp (-t)*Real.exp t=1:=by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  have HP:t^(ν-1/2)*Real.sqrt t=t^ν:=by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add ht]; congr 1; ring
  calc _ = (Real.exp (-t)*Real.exp t)*(t^(ν-1/2)*Real.sqrt t)*((2:ℝ)^(1-ν)/Real.Gamma ν)*BesselK ν t:=by ring
    _=_:=by rw [HE,HP,one_mul]; ring

end StudentMix
