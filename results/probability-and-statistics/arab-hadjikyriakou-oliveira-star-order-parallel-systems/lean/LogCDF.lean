import Base
import KernelRatio
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
open Real StarEndpoint
namespace ExpStar
noncomputable section
lemma log_one_deriv {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    HasDerivAt (fun x => log (oneCDF x t)) (K t r) r := by
  have hd : HasDerivAt (fun x : ℝ => -x*t) (-t) r := by
    simpa using (hasDerivAt_id' r).neg.mul_const t
  have hd' := (hd.exp.const_sub 1).log (show 1-exp (-r*t) ≠ 0 from (one_pos hr ht).ne')
  have hp := Real.exp_pos (r*t)
  have hq := den_pos hr ht
  have he : -(exp (-r*t) * (-t)) / (1 - exp (-r*t)) = K t r := by
    unfold K
    rw [neg_mul, Real.exp_neg, show 1 - (exp (r*t))⁻¹ = (exp (r*t)-1)/exp (r*t) by field_simp]
    field_simp
  rw [← he]; exact hd'
def sepLog (s t a x : ℝ) :=
  log (oneCDF x t) - (K t a / K s a) * log (oneCDF x s)
lemma sepLog_deriv {r s t : ℝ} (a : ℝ) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    HasDerivAt (sepLog s t a) (K t r - (K t a / K s a) * K s r) r :=
  (log_one_deriv hr ht).sub ((log_one_deriv hr hs).const_mul _)
end
end ExpStar
