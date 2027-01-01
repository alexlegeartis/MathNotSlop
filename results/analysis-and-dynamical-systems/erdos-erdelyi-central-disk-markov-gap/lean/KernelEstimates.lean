import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Real
namespace KernelEstimates
lemma poisson {a c : ℝ} (ha : 0 ≤ a) (hu : a < 1) (hc : |c| ≤ 1) :
    (1-a^2)/(1+a^2) ≤ (1-a^2)*(1+a^2)/((1+a^2)^2-4*a^2*c^2) := by
  have h1 : 0 < 1-a^2 := by nlinarith
  have h2 : c^2 ≤ 1 := by nlinarith [sq_abs c,abs_nonneg c]
  have h3 : 0 < (1+a^2)^2-4*a^2*c^2 := by
    nlinarith only [sq_pos_of_pos h1, mul_le_mul_of_nonneg_left h2 (sq_nonneg a)]
  rw [div_le_div_iff₀ (by positivity) h3]
  nlinarith only [mul_nonneg h1.le (show 0 ≤ 4*a^2*c^2 by positivity)]

lemma paired {a c : ℝ} (ha : 0 ≤ a) (hu : a < 1) (hc : |c| ≤ 1) :
    (1-a^2)/(1+a^2) ≤ ((1-a^2)/(1+a^2-2*a*c)+(1-a^2)/(1+a^2+2*a*c))/2 := by
  have h := abs_le.mp hc
  have hp : 0 < 1+a^2-2*a*c := by nlinarith [sq_pos_of_pos (sub_pos.mpr hu),h.2]
  have hm : 0 < 1+a^2+2*a*c := by nlinarith [sq_pos_of_pos (sub_pos.mpr hu),h.1]
  refine (poisson ha hu hc).trans_eq ?_
  let X := 1+a^2-2*a*c
  let Y := 1+a^2+2*a*c
  have hXY : (1+a^2)^2-4*a^2*c^2=X*Y := by dsimp [X,Y]; ring
  rw [hXY]
  change (1-a^2)*(1+a^2)/(X*Y) = ((1-a^2)/X+(1-a^2)/Y)/2
  have he : 1+a^2=(X+Y)/2 := by dsimp [X,Y]; ring
  rw [he]
  have hx : X≠0 := hp.ne'
  have hy : Y≠0 := hm.ne'
  field_simp [hx,hy] <;> ring

lemma denom {η x y : ℝ} (hp : 0 < η) (he : η ≤ 1/16)
    (hx : -1 ≤ x) (hx' : x ≤ π+1) (hy : 0 ≤ y) (hy' : y ≤ η/4) :
    (x-π/2)^2+(y+η)^2 < 10 := by
  have h : π < 22/7 := by linarith [Real.pi_lt_d4]
  have h1 : |x-π/2| < 3 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h2 : |y+η| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  nlinarith [sq_abs (x-π/2),sq_abs (y+η),abs_nonneg (x-π/2),abs_nonneg (y+η)]

lemma log_lower {v : ℝ} (hv : 0 ≤ v) : v/(1+v) ≤ Real.log (1+v) := by
  have hp : 0 < 1+v := by positivity
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  rw [show v/(1+v) = 1-(1+v)⁻¹ by field_simp; ring]
  linarith

lemma green {η x y : ℝ} (hp : 0 < η) (he : η ≤ 1/16)
    (hx : -1 ≤ x) (hx' : x ≤ π+1) (hy : 0 ≤ y) (hy' : y ≤ η/4) :
    η*y/10 ≤ Real.log (1+4*η*y/((x-π/2)^2+(y-η)^2))/2 := by
  let d := (x-π/2)^2+(y-η)^2
  have hd : 0 < d := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (by linarith))
  have hu : d+4*η*y < 10 := by unfold d; nlinarith only [denom hp he hx hx' hy hy']
  have hb := log_lower (show 0 ≤ 4*η*y/d by positivity)
  have heq : 4*η*y/d/(1+4*η*y/d) = 4*η*y/(d+4*η*y) := by field_simp <;> ring
  rw [heq] at hb
  have hh : η*y/5 ≤ 4*η*y/(d+4*η*y) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left (show d+4*η*y ≤ 20 by linarith) (mul_nonneg hp.le hy)]
  change η*y/10 ≤ Real.log (1+4*η*y/d)/2
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by linarith only [hh.trans hb])
end KernelEstimates
