import Euclid
import Strict
namespace QHyp
open Set Filter
open scoped Topology Interval
theorem upper {n : ℕ} (H : BallUpper n) {x y : V n}
    (hx : 0<deltaB x) (hy : 0<deltaB y) (hne : x≠y) :
    k deltaB x y < 2*Real.arsinh (tRatio x y) := by
  let R := max ‖x‖ ‖y‖
  let a := (1+R)/2
  have hR : 0≤R := (norm_nonneg x).trans (le_max_left _ _)
  have hR1 : R<1 := max_lt ((deltaB_pos_iff x).mp hx) ((deltaB_pos_iff y).mp hy)
  have ha : 0<a := by dsimp [a]; positivity
  have ha1 : a<1 := by dsimp [a]; linarith
  have hD : 0<1-R^2 := by nlinarith
  have hxR : ‖x‖≤R := le_max_left _ _
  have hyR : ‖y‖≤R := le_max_right _ _
  have hX : 1-R^2≤1-‖x‖^2 := by nlinarith [norm_nonneg x]
  have hY : 1-R^2≤1-‖y‖^2 := by nlinarith [norm_nonneg y]
  have hs : 1-R^2≤√((1-‖x‖^2)*(1-‖y‖^2)) := by
    have H := mul_le_mul hX hY hD.le (hD.le.trans hX)
    rw [←pow_two] at H
    simpa [Real.sqrt_sq hD.le] using Real.sqrt_le_sqrt H
  have h : ‖x-y‖/√((1-‖x‖^2)*(1-‖y‖^2)) ≤ tRatio x y/a := by
    calc
      _ ≤ ‖x-y‖/(1-R^2) := div_le_div_of_nonneg_left (norm_nonneg _) hD hs
      _ = _ := by
        unfold tRatio
        rw [ball_min]
        change ‖x-y‖/(1-R^2)=‖x-y‖/(2*(1-R))/((1+R)/2)
        field_simp [hD.ne',show 1-R≠0 by linarith,show 1+R≠0 by linarith]
        <;> ring
  calc
    _ ≤ _ := H x y hx hy
    _ ≤ a*(2*Real.arsinh (tRatio x y/a)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.arsinh_le_arsinh.mpr h) (by norm_num)) ha.le
    _ < _ := by linarith [strict_scaled_arsinh ha ha1 ((t_pos_iff hx hy).mpr hne)]
theorem m_lt_upper {t : ℝ} (ht : 0<t) :
    2*Real.log (1+t)<2*Real.arsinh t := by
  have H : 1<√(1+t^2) := by
    have := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ)≤1) (show 1<1+t^2 by nlinarith)
    simpa using this
  unfold Real.arsinh
  linarith [Real.strictMonoOn_log (mem_Ioi.mpr (show 0<1+t by positivity))
    (mem_Ioi.mpr (show 0<t+√(1+t^2) by positivity)) (show 1+t<t+√(1+t^2) by linarith)]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem radial {y : E} (hy : 0<deltaB y) : k deltaB 0 y=jB 0 y := by
  apply le_antisymm _ (ball_lower (by simp [deltaB]) hy)
  by_cases H : y=0
  · subst y; simp [k_self (show 0<deltaB (0:E) by simp [deltaB]),jB,deltaB]
  have hR : 0<‖y‖ := norm_pos_iff.mpr H
  have hR1 : ‖y‖<1 := (deltaB_pos_iff y).mp hy
  let p := ball_path (show 0<deltaB (0:E) by simp [deltaB]) hy
  apply (k_le p).trans
  have hcost : cost p=Real.log (1/(1-‖y‖)) := by
    unfold cost
    change (∫ s in 0..‖y-0‖, (deltaB (straight 0 y s))⁻¹)=_
    rw [sub_zero]
    calc
      _ = ∫ s in 0..‖y‖, (1-s)⁻¹ := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hR.le]
        intro s hs
        simp [deltaB,straight,norm_smul,Real.norm_eq_abs,abs_div,abs_of_nonneg hs.1,
          abs_of_nonneg hR.le,hR.ne']
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ => s⁻¹),sub_zero,
          integral_inv_of_pos (by linarith) (by norm_num)]
  rw [hcost]
  unfold jB deltaB
  simp only [norm_zero,sub_zero,zero_sub,norm_neg]
  rw [min_eq_right (by linarith [norm_nonneg y])]
  apply le_of_eq
  congr 1; field_simp [show 1-‖y‖≠0 by linarith]; ring
end QHyp
