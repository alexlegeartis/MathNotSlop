import CounterRegular
import Mathlib.Analysis.Convex.Deriv
open scoped BigOperators ENNReal Topology Matrix
open MeasureTheory Filter Set Function Matrix Finset
namespace BS
noncomputable section

theorem plateauG_concave : ConcaveOn ℝ (Ici 0) plateauG := by
  apply concaveOn_of_deriv2_nonpos (convex_Ici _) plateauG_C2.continuous.continuousOn
  · exact fun u _=>(plateauG_deriv u).differentiableAt.differentiableWithinAt
  · rw [show deriv plateauG=plateauGp by funext u; exact (plateauG_deriv u).deriv]
    exact fun u _=>(plateauGp_deriv u).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [Function.iterate_succ_apply',Function.iterate_one,
      show deriv plateauG=plateauGp by funext t; exact (plateauG_deriv t).deriv,
      (plateauGp_deriv u).deriv]
    unfold plateauGpp
    split_ifs with h
    · norm_num
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

def sumV (x : V2) := x 0+x 1
theorem sumV_ge_norm (x : V2) (hx : NN x) : ‖x‖≤sumV x := by
  have h0 := hx 0
  have h1 := hx 1
  apply (pi_norm_le_iff_of_nonneg (show 0≤sumV x from add_nonneg h0 h1)).2
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (hx i)]
  fin_cases i
  · change x 0≤sumV x; unfold sumV; linarith
  · change x 1≤sumV x; unfold sumV; linarith

theorem ex_sumV_proper : ProperV sumV := by
  refine ⟨?_,fun t=>⟨t+1,fun x hx hR=>?_⟩⟩
  · exact ((continuous_apply (0:Fin 2)).add (continuous_apply 1)).continuousOn
  · linarith [sumV_ge_norm x hx]

theorem ex_sumV_bound (e : Unit) (x : V2) (hx : NN x) : sumV (pop exA e x)≤5 := by
  have h1 := hx 1
  have hb : x 1/(1+x 1)≤1 := (div_le_iff₀ (by linarith)).2 (by linarith)
  have hc : x 1/(2*(1+x 1))≤1 := (div_le_iff₀ (by linarith)).2 (by linarith)
  unfold sumV
  rw [ex_pop0,ex_pop1]
  linarith [plateauG_bound (x 0)]

theorem ex_A2_exact_sum_witness : A2 detμ exA := by
  refine ⟨sumV,fun _=>(1/2:ℝ),fun _=>5,ex_sumV_proper,measurable_const,measurable_const,?_,?_,?_,?_⟩
  · intro e; norm_num
  · intro e x hx
    have H := sumV_ge_norm x hx
    linarith [ex_sumV_bound e x hx,norm_nonneg x]
  · simp [logPlus,logMinus,lintegral_const]
    have hp : 0<Real.log 2 := Real.log_pos (by norm_num)
    rw [ENNReal.ofReal_of_nonpos (by linarith : -Real.log 2≤0)]
    exact ENNReal.ofReal_pos.mpr hp
  · simp [logPlus,lintegral_const]

theorem frac_mono {u v : ℝ} (hu : 0≤u) (huv : u≤v) :
    u/(1+u)≤v/(1+v) := by
  have hv : 0≤v := hu.trans huv
  apply (div_le_div_iff₀ (by linarith : 0<1+u) (by linarith : 0<1+v)).2
  nlinarith
theorem frac_half_mono {u v : ℝ} (hu : 0≤u) (huv : u≤v) :
    u/(2*(1+u))≤v/(2*(1+v)) := by
  have hv : 0≤v := hu.trans huv
  apply (div_le_div_iff₀ (by linarith : 0<2*(1+u)) (by linarith : 0<2*(1+v))).2
  nlinarith
theorem ex_order_preserving (e : Unit) (x y : V2) (hx : NN x) (hxy : ∀i,x i≤y i) :
    ∀i,pop exA e x i≤pop exA e y i := by
  intro i
  fin_cases i
  · change pop exA e x 0≤pop exA e y 0
    rw [ex_pop0,ex_pop0]
    exact add_le_add (plateauG_mono (hxy 0)) (frac_mono (hx 1) (hxy 1))
  · change pop exA e x 1≤pop exA e y 1
    rw [ex_pop1,ex_pop1]
    exact frac_half_mono (hx 1) (hxy 1)
end
end BS
