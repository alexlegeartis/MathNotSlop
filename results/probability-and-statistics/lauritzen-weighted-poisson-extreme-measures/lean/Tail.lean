import Moments
open Real
namespace Lauritzen
lemma tail_bound {n x c s : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hs : s ≤ n^4*x) :
    s * exp (-c * max n x) ≤ 2/c*n^4*exp (-c*n/2) := by
  have he : x * exp (-c*x/2) ≤ 2/c := by
    rw [le_div_iff₀ hc]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (c*x/2))
      (Real.exp_pos (-c*x/2)).le
    rw [← Real.exp_add, show c*x/2 + -c*x/2 = 0 by ring, Real.exp_zero] at h
    nlinarith [Real.exp_pos (-c*x/2)]
  have hmax : -c * max n x ≤ -c*n/2 + -c*x/2 := by
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left n x) hc.le,
      mul_le_mul_of_nonneg_left (le_max_right n x) hc.le]
  calc
    _ ≤ n^4*x * exp (-c * max n x) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ n^4*x * exp (-c*n/2 + -c*x/2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmax) (by positivity)
    _ = x * exp (-c*x/2) * (n^4*exp (-c*n/2)) := by rw [Real.exp_add]; ring
    _ ≤ _ := by rw [mul_assoc (2/c)]; exact mul_le_mul_of_nonneg_right he (by positivity)
end Lauritzen
