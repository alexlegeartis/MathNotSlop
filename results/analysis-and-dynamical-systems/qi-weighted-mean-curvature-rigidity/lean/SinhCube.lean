import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic
open Real Set
namespace QiScalar
private lemma rise {f : ℝ → ℝ} (hc : Continuous f) (hz : f 0 = 0)
    (hd : ∀ x : ℝ, 0 < x → 0 < deriv f x) {x : ℝ} (hx : 0 < x) : 0 < f x := by
  have h : StrictMonoOn f (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn
    (by rw [interior_Ici]; exact hd)
  simpa only [hz] using h (mem_Ici.mpr (le_rfl : (0:ℝ) ≤ 0)) (mem_Ici.mpr hx.le) hx
private lemma c2 {x : ℝ} (hx : 0 < x) : 0 < cosh x - 1 - x^2/2 := by
  refine rise (f:=fun t => cosh t - 1 - t^2/2) (by fun_prop) (by simp) ?_ hx
  intro t ht
  erw [(((hasDerivAt_cosh t).sub_const 1).sub ((hasDerivAt_pow 2 t).div_const 2)).deriv]
  norm_num <;> linarith [self_lt_sinh_iff.mpr ht]
private lemma s3 {x : ℝ} (hx : 0 < x) : 0 < sinh x - x - x^3/6 := by
  refine rise (f:=fun t => sinh t - t - t^3/6) (by fun_prop) (by simp) ?_ hx
  intro t ht
  erw [(((hasDerivAt_sinh t).sub (hasDerivAt_id' t)).sub ((hasDerivAt_pow 3 t).div_const 6)).deriv]
  norm_num <;> try assumption
  linarith [c2 ht]
private lemma gap {x : ℝ} (hx : 0 < x) : 0 < x*cosh x - sinh x := by
  refine rise (f:=fun t => t*cosh t - sinh t) (by fun_prop) (by simp) ?_ hx
  intro t ht
  erw [(((hasDerivAt_id' t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t)).deriv]
  linarith [mul_pos ht (sinh_pos_iff.mpr ht)]
theorem sinh_cube {x : ℝ} (hx : 0 < x) : x^3*cosh x < sinh x^3 := by
  apply sub_pos.mp
  refine rise (f:=fun t => sinh t^3 - t^3*cosh t) (by fun_prop) (by simp) ?_ hx
  intro t ht
  erw [(((hasDerivAt_sinh t).pow 3).sub ((hasDerivAt_pow 3 t).mul (hasDerivAt_cosh t))).deriv]
  have h : t^2 + t^4/3 < sinh t ^ 2 := by
    have hs : t+t^3/6 < sinh t := by linarith [s3 ht]
    nlinarith [pow_lt_pow_left₀ hs (by positivity) (by decide : (2:ℕ) ≠ 0), pow_pos ht 6]
  norm_num <;> try assumption
  linarith [mul_lt_mul_of_pos_right h (cosh_pos t), mul_pos (pow_pos ht 3) (gap ht)]
theorem mgf_neg {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    2*d^3*cosh (d*t)/sinh (d*t)^3 - 2/t^3 < 0 := by
  rw [sub_neg, div_lt_div_iff₀ (pow_pos (sinh_pos_iff.mpr (mul_pos hd ht)) 3) (pow_pos ht 3)]
  linarith [sinh_cube (mul_pos hd ht)]
end QiScalar
