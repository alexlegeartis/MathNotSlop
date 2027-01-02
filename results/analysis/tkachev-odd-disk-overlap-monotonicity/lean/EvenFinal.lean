import Even
import Source
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
open Real
namespace Tk
/-- Castillo–Rafaeli, Corollary 2.5 at (α,β)=(1,0). Since the angular
zero is 2 arcsin r, twice the spectral scale k+1 appears here. -/
def EvenScaleInput : Prop := ∀ k : ℕ, 1 ≤ k → ∀ r s : ℝ, 0 < r → 0 < s →
    FirstRoot k 0 (r^2) → FirstRoot (k+1) 0 (s^2) →
    (2*(k:ℝ)+2)*arcsin r ≤ (2*(k:ℝ)+4)*arcsin s
lemma even_step (J : JacobiInput) (T : TkachevInput) (E : EvenScaleInput)
    (k : ℕ) (hk : 1 ≤ k) : beta (2*(k+1)) < beta (2*(k+2)) := by
  let n := 2*(k+1)
  let m := 2*(k+2)
  let r := rho n
  let s := rho m
  have dn : 2 ≤ n := by unfold n; omega
  have dm : 2 ≤ m := by unfold m; omega
  have hn : (2:ℝ) ≤ n := by exact_mod_cast dn
  have nm : (n:ℝ) < m := by exact_mod_cast (show n<m by unfold n m; omega)
  have pn : (0:ℝ) < n := by linarith
  have pm := pn.trans nm
  have pr : 0 < r := T.radius_pos _ dn
  have ps : 0 < s := T.radius_pos _ dm
  have fr : FirstRoot k 0 (r^2) := root_data J T hk (by decide)
  have fs : FirstRoot (k+1) 0 (s^2) := root_data J T (by omega) (by decide)
  have hr : r < 1 := by nlinarith [fr.2.1]
  have hs : s < 1 := by nlinarith [fs.2.1]
  have e : (n:ℝ)*arcsin r ≤ (m:ℝ)*arcsin s := by
    have e0 := E k hk r s pr ps fr fs
    unfold n m
    push_cast
    linarith
  have ar := sin_arcsin (by linarith : -1 ≤ r) hr.le
  have as' := sin_arcsin (by linarith : -1 ≤ s) hs.le
  have ang : angle n < arcsin r := by
    have h : sin (angle n) < r := by
      simpa [beta,r] using (lt_div_iff₀ (sin_angle_pos dn)).mp (T.overlap_gt n dn)
    by_contra! cmp
    have le : angle n ≤ π/2 := by
      unfold angle
      exact div_le_div_of_nonneg_left pi_pos.le (by norm_num) hn
    exact h.not_ge (ar ▸ sin_le_sin_of_le_of_le_pi_div_two (neg_pi_div_two_le_arcsin r) le cmp)
  let l := (n:ℝ)*arcsin r
  have pl : π < l := by
    unfold angle at ang
    exact (div_lt_iff₀ pn).mp ang |>.trans_eq (mul_comm _ _)
  have ey : l * (1/(n:ℝ)) = arcsin r := by unfold l; field_simp
  have ex : l * (1/(m:ℝ)) ≤ arcsin s := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ pm,mul_comm (arcsin s)]
    exact e
  have h := TkScalar.sinratio pl (one_div_pos.mpr pm) (one_div_lt_one_div_of_lt pn nm)
    (by rw [ey]; exact arcsin_lt_pi_div_two.mpr hr)
  rw [ey,ar,mul_one_div π,mul_one_div π] at h
  have t := sin_le_sin_of_le_of_le_pi_div_two
    (by have := pi_pos.trans pl; have := mul_pos this (one_div_pos.mpr pm); linarith [pi_pos] :
      -(π/2) ≤ l*(1/(m:ℝ))) (arcsin_lt_pi_div_two.mpr hs).le ex
  rw [as'] at t
  exact h.trans_le (div_le_div_of_nonneg_right t (sin_angle_pos dm).le)
theorem even_final (J : JacobiInput) (T : TkachevInput) (E : EvenScaleInput)
    (m : ℕ) (hm : 2 ≤ m) : beta (2*m) < beta (2*m+2) := by
  simpa only [show m-1+1=m by omega,show 2*(m-1+2)=2*m+2 by omega] using
    even_step J T E (m-1) (by omega)
end Tk
