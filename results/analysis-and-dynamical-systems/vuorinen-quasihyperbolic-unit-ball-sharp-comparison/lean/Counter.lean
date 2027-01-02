import Bounds
namespace QHyp
open Set
theorem rational_counter {n : ℕ} (H : HalfFormula n) :
    let x := v2 n (3/4) (1/16)
    let y := v2 n (3/4) (-(1/16))
    0<deltaB x ∧ 0<deltaB y ∧ mB x y<k deltaB x y := by
  dsimp only
  let x := v2 n (3/4) (1/16)
  let y := v2 n (3/4) (-(1/16))
  have hs : (√(145:ℝ))^2=145 := Real.sq_sqrt (by norm_num)
  have ht : (√(17:ℝ))^2=17 := Real.sq_sqrt (by norm_num)
  have h145 : √(145:ℝ)<121/10 := by nlinarith [Real.sqrt_nonneg (145:ℝ)]
  have h17 : 41/10<√(17:ℝ) := by nlinarith [Real.sqrt_nonneg (17:ℝ)]
  have hxN : ‖x‖=√145/16 := by
    have A : ‖x‖^2=145/256 := by
      change ‖v2 n (3/4) (1/16)‖^2=145/256
      rw [v2_norm_sq]; norm_num
    have B : (√(145:ℝ)/16)^2=145/256 := by rw [div_pow,hs]; norm_num
    nlinarith [norm_nonneg x,Real.sqrt_nonneg (145:ℝ)]
  have hyN : ‖y‖=√145/16 := by
    have A : ‖y‖^2=145/256 := by
      change ‖v2 n (3/4) (-(1/16))‖^2=145/256
      rw [v2_norm_sq]; norm_num
    have B : (√(145:ℝ)/16)^2=145/256 := by rw [div_pow,hs]; norm_num
    nlinarith [norm_nonneg y,Real.sqrt_nonneg (145:ℝ)]
  have hL : ‖x-y‖=1/8 := by
    have A : ‖x-y‖^2=1/64 := by
      change ‖v2 n (3/4) (1/16)-v2 n (3/4) (-(1/16))‖^2=1/64
      rw [v2_sub,v2_norm_sq]; norm_num
    nlinarith [norm_nonneg (x-y)]
  have hx : 0<deltaB x := by unfold deltaB; rw [hxN]; linarith
  have hy : 0<deltaB y := by unfold deltaB; rw [hyN]; linarith
  change 0<deltaB x ∧ 0<deltaB y ∧ _
  refine ⟨hx,hy,?_⟩
  have hxH : deltaH x=1/4 := by norm_num [x,deltaH]
  have hyH : deltaH y=1/4 := by norm_num [y,deltaH]
  have hl := half_lower hx hy
  rw [H _ _ (by rw [hxH]; norm_num) (by rw [hyH]; norm_num),hxH,hyH,hL,
    ←Real.sqrt_sq (show 0≤(1/4:ℝ) by norm_num)] at hl
  have hK : 2*Real.arsinh (1/4)≤k deltaB x y := by convert hl using 2 <;> norm_num
  apply lt_of_lt_of_le _ hK
  have hS : √(1+(1/4:ℝ)^2)=√17/4 := by
    have A : (√(1+(1/4:ℝ)^2))^2=17/16 := by rw [Real.sq_sqrt] <;> norm_num
    have B : (√(17:ℝ)/4)^2=17/16 := by rw [div_pow,ht]; norm_num
    nlinarith [Real.sqrt_nonneg (17:ℝ),Real.sqrt_nonneg (1+(1/4:ℝ)^2)]
  have hpos : 0<16-√(145:ℝ) := by linarith
  have hM : tRatio x y=1/(16-√145) := by
    unfold tRatio deltaB
    rw [hxN,hyN,min_self,hL]
    field_simp [hpos.ne',show 1-√(145:ℝ)/16 ≠0 by linarith] <;> ring
  have hB : 1+1/(16-√(145:ℝ))<49/39 := by
    have hh := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<39/10) (show 39/10<16-√(145:ℝ) by linarith)
    linarith
  rw [mB,hM,Real.arsinh,hS]
  have hc : 1+1/(16-√(145:ℝ))<1/4+√17/4 := by linarith
  have hd : 0<1+1/(16-√(145:ℝ)) := by positivity
  exact mul_lt_mul_of_pos_left (Real.strictMonoOn_log (mem_Ioi.mpr hd) (mem_Ioi.mpr (hd.trans hc)) hc) (by norm_num)
end QHyp
