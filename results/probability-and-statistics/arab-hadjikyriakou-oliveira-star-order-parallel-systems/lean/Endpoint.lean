import Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open Filter Real
open scoped Topology
namespace StarEndpoint
noncomputable section
def H (x : ℝ) := if x = 0 then 1 else (exp x - 1)/x

lemma H_deriv : HasDerivAt H (1/2) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro ε he
  have ha : Tendsto (fun x : ℝ => |x|) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := ({0}ᶜ : Set ℝ)))).abs
  filter_upwards [ha.eventually (gt_mem_nhds he), ha.eventually (gt_mem_nhds zero_lt_one),
    self_mem_nhdsWithin] with x hε h1 hn
  have hx : x ≠ 0 := hn
  have hb := Real.exp_bound (x := x) (le_of_lt h1) (n := 3) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  rw [Real.dist_eq, zero_add, smul_eq_mul]
  simp only [H, if_neg hx, if_true]
  rw [show x⁻¹ * ((exp x - 1) / x - 1) - 1/2 =
      (exp x - (1 + x + x^2/2)) / x^2 by field_simp; ring,
    abs_div, abs_pow, div_lt_iff₀ (pow_pos (abs_pos.mpr hx) 2)]
  have he' : |x| < ε := hε
  nlinarith [mul_lt_mul_of_pos_right he' (pow_pos (abs_pos.mpr hx) 2),
    pow_nonneg (abs_nonneg x) 3]

def factor (a t : ℝ) := H (-a*t)
lemma factor_deriv (a : ℝ) : HasDerivAt (factor a) (-a/2) 0 := by
  have h : HasDerivAt H (1/2) (-a*0) := by simpa using H_deriv
  have g : HasDerivAt (fun t : ℝ => -a*t) (-a) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul (-a)
  change HasDerivAt (fun t=>H (-a*t)) (-a/2) 0
  simpa [Function.comp_def, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h.comp 0 g
lemma factor_eq {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    factor a t = (1 - exp (-a*t))/(a*t) := by
  unfold factor H
  rw [if_neg (mul_ne_zero (neg_ne_zero.mpr ha.ne') ht.ne')]
  field_simp
  ring
end
end StarEndpoint
