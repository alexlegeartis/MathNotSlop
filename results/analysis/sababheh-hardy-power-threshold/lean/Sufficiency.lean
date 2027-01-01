import Core
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
namespace HardyPower
open Filter Topology MeasureTheory Set Real
open scoped ENNReal
noncomputable section
lemma rpow_bound {a u B:ℝ} (ha:1≤a) (hu:0≤u) (h:u≤B) :
    u^a≤B^(a-1)*u := by
  by_cases hz:u=0
  · subst u
    rw [Real.zero_rpow (by linarith : a≠0),mul_zero]
  · have hp := lt_of_le_of_ne hu (Ne.symm hz)
    rw [show a=(a-1)+1 by ring,Real.rpow_add hp,Real.rpow_one]
    rw [show a-1+1-1=a-1 by ring]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu h (sub_nonneg.mpr ha)) hu
lemma rpow_times {a B:ℝ} (ha:1≤a) (hB:0≤B) : B^(a-1)*B=B^a := by
  by_cases h0:B=0
  · subst B
    rw [mul_zero,Real.zero_rpow (by linarith : a≠0)]
  · have hp : 0<B:=lt_of_le_of_ne hB (Ne.symm h0)
    conv_lhs => rhs; rw [←Real.rpow_one B]
    rw [←Real.rpow_add hp,show a-1+1=a by ring]

lemma term_bound {a u B d:ℝ} (ha:1≤a) (hu:0≤u) (h:u≤B) (hd:0<d) :
    ENNReal.ofReal (u^a/d)≤ENNReal.ofReal (B^(a-1))*ENNReal.ofReal (u/d) := by
  rw [←ENNReal.ofReal_mul (Real.rpow_nonneg (hu.trans h) _)]
  apply ENNReal.ofReal_le_ofReal
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (rpow_bound ha hu h) hd.le

lemma scale_rhs {a C B:ℝ} (ha:1≤a) (hB:0≤B) (hC:0≤C) :
    ENNReal.ofReal (B^(a-1))*ENNReal.ofReal (C*B)=ENNReal.ofReal (C*B^a) := by
  rw [←ENNReal.ofReal_mul (Real.rpow_nonneg hB _)]
  congr 1
  rw [mul_left_comm, rpow_times ha hB]

theorem circle_sufficient (H:CircleHardyInput) {a:ℝ} (ha:1≤a) : CircleBound a := by
  obtain ⟨C,hC,h⟩:=H
  refine ⟨C,hC,fun f hf=>?_⟩
  let B:=L1norm μcircle f
  have E (n:ℕ) : cTerm a f n≤ENNReal.ofReal (B^(a-1))*cTerm 1 f n := by
    unfold cTerm
    rw [Real.rpow_one]
    exact term_bound ha (norm_nonneg _) (FT_bound hf.1 _) (by positivity)
  calc
    cPower a f ≤ ∑' n:ℕ,ENNReal.ofReal (B^(a-1))*cTerm 1 f n := ENNReal.tsum_le_tsum E
    _ = ENNReal.ofReal (B^(a-1))*cPower 1 f := by rw [cPower,ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal (B^(a-1))*ENNReal.ofReal (C*B) := by gcongr; exact h f hf
    _ = _ := scale_rhs ha (L1norm_nonneg _ _) hC.le

theorem line_sufficient (H:LineHardyInput) {a:ℝ} (ha:1≤a) : LineBound a := by
  obtain ⟨C,hC,h⟩:=H
  refine ⟨C,hC,fun f hf=>?_⟩
  let B:=L1norm volume f
  have E (ξ:ℝ) (hξ:ξ∈Ioi 0) : lTerm a f ξ≤ENNReal.ofReal (B^(a-1))*lTerm 1 f ξ := by
    unfold lTerm
    rw [Real.rpow_one]
    exact term_bound ha (norm_nonneg _) (FT_bound hf.1 _) hξ
  calc
    lPower a f ≤ ∫⁻ ξ in Ioi 0,ENNReal.ofReal (B^(a-1))*lTerm 1 f ξ ∂volume := by
      unfold lPower
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      exact E ξ hξ
    _ = ENNReal.ofReal (B^(a-1))*lPower 1 f := by rw [lPower,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (B^(a-1))*ENNReal.ofReal (C*B) := by gcongr; exact h f hf
    _ = _ := scale_rhs ha (L1norm_nonneg _ _) hC.le
end
end HardyPower
