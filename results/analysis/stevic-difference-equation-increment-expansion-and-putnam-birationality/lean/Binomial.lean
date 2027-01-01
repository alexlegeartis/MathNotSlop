import Base
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
namespace Stevic
open Filter Set Topology Asymptotics
noncomputable section
def bp (r z : ℝ) := 1+r*z+r*(1+r)/2*z^2+r*(1+r)*(2+r)/6*z^3
def remF (r z : ℝ) := 1 - (1-z)^r * bp r z
def coefF (r z : ℝ) := (1-z)^(r-1)*(r*(1+r)*(2+r)*(3+r)/6)
lemma remD (r z : ℝ) (hz : z < 1) :
    HasDerivAt (remF r) (coefF r z*z^3) z := by
  have x := hasDerivAt_id' z
  have h := (x.const_sub 1).rpow_const (p:=r) (Or.inl (sub_pos.mpr hz).ne')
  have p := ((((x.const_mul r).const_add 1).add
      ((x.pow 2).const_mul (r*(1+r)/2))).add
      ((x.pow 3).const_mul (r*(1+r)*(2+r)/6)))
  unfold remF bp coefF
  convert ((h.mul p).const_sub 1) using 1 <;> try rfl
  all_goals
    norm_num
    try rw [show (1-z)^r = (1-z)^(r-1)*(1-z) by
      simpa using Real.rpow_add_one (sub_pos.mpr hz).ne' (r-1)]
    try ring

lemma binomial4 (r : ℝ) :
    (fun z : ℝ => (1-z)^(-r) - bp r z) =O[𝓝 0] (fun z => z^4) := by
  have hc : ContinuousAt (coefF r) 0 := by
    unfold coefF
    fun_prop (disch := norm_num)
  have hg : ContinuousAt (fun z : ℝ => (1-z)^(-r)) 0 := by
    fun_prop (disch := norm_num)
  let C := ‖coefF r 0‖ + 1
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨d,hd,hb⟩ := Metric.eventually_nhds_iff.mp
    (hc.norm.eventually (gt_mem_nhds (show ‖coefF r 0‖ < C by unfold C; linarith)))
  refine IsBigO.of_bound (2*C) ?_
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (lt_min hd zero_lt_one),
    hg.norm.eventually (gt_mem_nhds (show ‖(1-(0:ℝ))^(-r)‖ < 2 by norm_num))] with z hz h2
  rw [Metric.mem_ball,dist_zero_right] at hz
  let s := Metric.closedBall (0:ℝ) ‖z‖
  have aux (x : ℝ) (hx : x ∈ s) : ‖x‖ ≤ ‖z‖ := by
    simpa [s,Metric.mem_closedBall] using hx
  have lt1 (x : ℝ) (hx : x ∈ s) : x < 1 :=
    (le_abs_self x).trans_lt ((aux x hx).trans_lt (lt_min_iff.mp hz).2)
  have bound (x : ℝ) (hx : x ∈ s) : ‖coefF r x*x^3‖ ≤ C*‖z‖^3 := by
    rw [norm_mul,norm_pow]
    have b : ‖coefF r x‖ < C := hb (by rw [dist_zero_right]; exact (aux x hx).trans_lt (lt_min_iff.mp hz).1)
    exact mul_le_mul b.le (pow_le_pow_left₀ (norm_nonneg _) (aux x hx) _) (by positivity) hC
  have m := (convex_closedBall (0:ℝ) ‖z‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (remD r x (lt1 x hx)).hasDerivWithinAt) bound
    (Metric.mem_closedBall_self (norm_nonneg _)) (show z ∈ s by simp [s])
  rw [show remF r 0 = 0 by simp [remF,bp],sub_zero,sub_zero] at m
  have zp := sub_pos.mpr (lt1 z (by simp [s]))
  rw [show (1-z)^(-r)-bp r z = (1-z)^(-r)*remF r z by
    unfold remF
    rw [mul_sub,mul_one,←mul_assoc,←Real.rpow_add zp,neg_add_cancel,Real.rpow_zero,one_mul],
    norm_mul,norm_pow]
  calc
    _ ≤ 2 * (C * ‖z‖^3 * ‖z‖) := mul_le_mul h2.le m (norm_nonneg _) (by norm_num)
    _ = _ := by ring
end
end Stevic
