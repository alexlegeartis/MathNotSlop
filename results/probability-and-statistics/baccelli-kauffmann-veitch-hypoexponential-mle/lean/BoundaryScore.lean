import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BKV

-- t = sqrt n. Exact remainder, so no Taylor expansion of the restricted MLE.
theorem boundary_score_exact {g t : ℝ} (hg : 0 < g) (ht : 0 < t)
    (m s : ℝ) :
    t*(s/6-m^2/4) =
      t*(-1/g^2+s/6) + t*(2/g-m)/g - (t*(2/g-m))^2/(4*t) := by
  field_simp
  <;> ring

theorem boundary_score_iff {g t : ℝ} (hg : 0 < g) (ht : 0 < t)
    (m s : ℝ) :
    s ≤ 3/2*m^2 ↔
      t*(-1/g^2+s/6) + t*(2/g-m)/g ≤ (t*(2/g-m))^2/(4*t) := by
  have e := boundary_score_exact hg ht m s
  constructor
  · intro h
    have hh : t*(s/6-m^2/4) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le (by linarith)
    linarith only [e,hh]
  · intro h
    by_contra hn
    have hh : 0 < t*(s/6-m^2/4) := mul_pos ht (by linarith)
    linarith only [e,h,hh]

theorem efficient_variance {g : ℝ} (hg : 0 < g) :
    7/(3*g^4) + 2/g*(-2/g^3) + (1/g)^2*(2/g^2) = 1/(3*g^4) := by
  field_simp
  <;> ring
end BKV
