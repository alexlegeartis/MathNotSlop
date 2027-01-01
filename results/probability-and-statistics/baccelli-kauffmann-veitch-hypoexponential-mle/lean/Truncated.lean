import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace BKV
open Real MeasureTheory
theorem truncated_moment {r a x : ℝ} (hr : 0 < r) (ha : 0 < a) (hx : 0 < x)
    (har : a*r ≤ 1) :
    (∫ t in (0:ℝ)..(x/r), exp ((a*r-1)*t)) ≤ 1 + a*x := by
  let k := a*r-1
  let F : ℝ → ℝ := fun t => a*r*t - exp (k*t)
  let D : ℝ → ℝ := fun t => a*r - exp (k*t)*k
  have hd : ∀ t, HasDerivAt F (D t) t := by
    intro t
    simpa [F,D,Pi.sub_def] using (((hasDerivAt_id' t).const_mul (a*r)).sub
      ((hasDerivAt_id' t).const_mul k).exp)
  have hc : Continuous D := by unfold D; fun_prop
  have hi : IntervalIntegrable D volume 0 (x/r) := hc.intervalIntegrable _ _
  have he : Continuous (fun t : ℝ => exp (k*t)) := by fun_prop
  change (∫ t in (0:ℝ)..(x/r), exp (k*t)) ≤ _
  calc
    _ ≤ ∫ t in (0:ℝ)..(x/r), D t := by
      apply intervalIntegral.integral_mono_on (div_pos hx hr).le (he.intervalIntegrable _ _) hi
      intro t ht
      have hb : exp (k*t) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr har) ht.1)
      have hs := mul_le_mul_of_nonneg_left hb (mul_pos ha hr).le
      dsimp [D,k] at *
      nlinarith only [hs]
    _ = F (x/r) - F 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi
    _ ≤ 1+a*x := by
      have h : a*r*(x/r) = a*x := by field_simp
      simp only [F,h,mul_zero,Real.exp_zero]
      linarith [Real.exp_pos (k*(x/r))]
end BKV
