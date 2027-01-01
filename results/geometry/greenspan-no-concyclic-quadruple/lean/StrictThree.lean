import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Greenspan
theorem strict_three {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : ‖z‖ = 1) (hne : x ≠ y) : ‖x+y+z‖ < 3 := by
  have hp : ‖x+y‖^2 + ‖x-y‖^2 = 2*‖x‖^2 + 2*‖y‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
    ring
  rw [hx,hy] at hp
  have hpos : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hsum : ‖x+y‖ < 2 := by
    apply lt_of_not_ge
    intro h
    nlinarith [sq_pos_of_pos hpos]
  exact lt_of_le_of_lt (norm_add_le (x+y) z) (by linarith)
end Greenspan
