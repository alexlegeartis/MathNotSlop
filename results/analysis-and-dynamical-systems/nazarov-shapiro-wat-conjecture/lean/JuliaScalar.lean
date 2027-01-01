import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace JuliaScalar

lemma re_lower {r u X k : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hu : 0 ≤ u) (hur : u ≤ r^2) (hk : k ≤ 1)
    (hd : 0 ≤ 1 - 2*X + u)
    (h : (r^2 - 2*r*X + u)*(1-u) ≤ k*(1 - 2*X + u)*(r^2-u)) :
    u*(1+r)/(r+u) ≤ X := by
  have hb := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk hd) (sub_nonneg.mpr hur)
  apply (div_le_iff₀ (by positivity : 0 < r+u)).mpr
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 2*(1-r))
  nlinarith only [h.trans hb]

lemma dist_upper {r u k D E : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hur : u < r^2) (hk : 0 ≤ k) (hk1 : k < 1)
    (hD : 0 ≤ D) (htri : D ≤ 1-r+E)
    (h : E^2*(1-u) ≤ k*D^2*(r^2-u)) :
    D ≤ (1-r)/(1-Real.sqrt k) := by
  have hs : Real.sqrt k < 1 := by
    nlinarith [Real.sq_sqrt hk, Real.sqrt_nonneg k]
  have hsq : E^2 ≤ (Real.sqrt k * D)^2 := by
    rw [mul_pow, Real.sq_sqrt hk]
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hur)
    exact le_trans (mul_le_mul_of_nonneg_left (by nlinarith : r^2-u ≤ 1-u)
      (sq_nonneg E)) h
  have he : E ≤ Real.sqrt k * D := by
    by_contra! hgt
    exact (not_lt_of_ge hsq) (sq_lt_sq' (by linarith [show 0 ≤ Real.sqrt k * D by positivity]) hgt)
  apply (le_div_iff₀ (sub_pos.mpr hs)).mpr
  nlinarith only [he,htri]
end JuliaScalar
