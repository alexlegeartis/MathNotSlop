import BasicTrig
open Real
namespace TkScalar
lemma first_pair {r : ℝ} (hr : 0 ≤ r) (h5 : 499999999 / 10^9 ≤ r^2) :
    1 / sin (π/3) < r / sin (π/5) := by
  have p3 : 0 < sin (π/3) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have p5 : 0 < sin (π/5) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have e : sin (π/3)^2 = 3/4 := Real.sq_sin_pi_div_three
  have hi : sin (π/5) < 3/5 := by
    have b := sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [pi_pos] : -(π/2) ≤ π/5)
      (by linarith [pi_gt_d2] : (63:ℝ)/100 ≤ π/2)
      (by linarith [pi_lt_d2] : π/5 < 63/100)
    exact b.trans_le ((sin_upper (by norm_num : (0:ℝ) ≤ 63/100)).trans (by norm_num))
  rw [div_lt_div_iff₀ p3 p5,one_mul]
  have a : (r * sin (π/3))^2 > (3/5:ℝ)^2 := by
    rw [mul_pow,e]
    linarith
  exact hi.trans (by nlinarith [mul_nonneg hr p3.le])
end TkScalar
