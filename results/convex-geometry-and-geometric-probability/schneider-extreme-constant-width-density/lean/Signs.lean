import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
namespace CW
theorem mesh_signs {D s h g ε : ℝ} (hs : 0 < s) (hg : 0 < g)
    (he : ε ≤ g/4) (err : |D - (1 + g*(4*s-h^2))| ≤ ε*(h^2+s)) :
    (h = 3 * Real.sqrt s / 2 → 1 < D) ∧
    (5 * Real.sqrt s / 2 ≤ h → D < 1) := by
  have e := abs_le.mp (err.trans (mul_le_mul_of_nonneg_right he
    (add_nonneg (sq_nonneg h) hs.le)))
  have gs := mul_pos hg hs
  constructor
  · intro hh
    have hz : 4*h^2 = 9*s := by rw [hh]; linarith only [Real.sq_sqrt hs.le]
    linarith only [e.1, congrArg (fun x : ℝ => g*x) hz, gs]
  · intro hh
    have hn := Real.sqrt_nonneg s
    have hz : 25*s ≤ 4*h^2 := by
      nlinarith only [Real.sq_sqrt hs.le,
        mul_nonneg (show 0 ≤ 2*h-5*Real.sqrt s by linarith)
          (show 0 ≤ 2*h+5*Real.sqrt s by linarith)]
    linarith only [e.2, mul_le_mul_of_nonneg_left hz hg.le, gs]
end CW
