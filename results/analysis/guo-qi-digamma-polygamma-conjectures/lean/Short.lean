import Mathlib.Tactic
namespace NegCert
noncomputable def term (n s : ℝ) := (n^2+2*n*s-3)/(n-s)^4+(3*s^2-n)/(n+s^2)^3
set_option maxHeartbeats 1200000 in
lemma tail (n s : ℝ) (hn : 2 ≤ n) (hs : 0 < s) (hu : s < 1) :
    (1-s)^3 * term n s ≤ 3/n^3 := by
  have hn0 : 0 < n := by linarith
  have ht : 0 < 1-s := by linarith
  have hd : 0 < n-s := by linarith
  have hA : (n^2+2*n*s-3)/(n-s)^4 ≤ 1/n^2 + 6*n*s/(n-s)^4 := by
    field_simp
    nlinarith only [sq_nonneg n, sq_nonneg (s*(s-2*n)), sq_nonneg (s*n)]
  have hB : (3*s^2-n)/(n+s^2)^3 ≤ 6*s^2/n^3 - 1/n^2 := by
    field_simp
    linarith only [show 0 ≤ 15*n^2*s^4+17*n*s^6+6*s^8 by positivity]
  have h1 : (1-s)*n^2 ≤ (n-s)^2 := by
    nlinarith [mul_nonneg (mul_nonneg hs.le hn0.le) (sub_nonneg.mpr hn)]
  have h2 : (1-s)^2*n^4 ≤ (n-s)^4 := by
    calc
      _ = ((1-s)*n^2)^2 := by ring
      _ ≤ ((n-s)^2)^2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = _ := by ring
  have h3 : (1-s)^3*(6*n*s/(n-s)^4) ≤ 6*s*(1-s)/n^3 := by
    field_simp
    <;> nlinarith only [h2, mul_le_mul_of_nonneg_left h2 (show 0 ≤ 6*s*(1-s) by positivity)]
  have h4 : (1-s)^3*s^2 ≤ s*(1-s) := by
    have h5 : s*(1-s)^2 ≤ 1 := by
      exact mul_le_one₀ hu.le (sq_nonneg _) (by nlinarith)
    nlinarith only [mul_le_mul_of_nonneg_left h5 (show 0 ≤ s*(1-s) by positivity)]
  have h6 : (1-s)^3*(6*s^2/n^3) ≤ 6*s*(1-s)/n^3 := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [h4]) (by positivity)
  have h7 : 6*s*(1-s)/n^3 + 6*s*(1-s)/n^3 ≤ 3/n^3 := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (2*s-1)]) (by positivity)
  unfold term
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hA hB) (show 0 ≤ (1-s)^3 by positivity), h3,h6,h7]
end NegCert
