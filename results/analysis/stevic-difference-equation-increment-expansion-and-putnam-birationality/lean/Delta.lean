import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Stevic
lemma mobius_recover {a b c d z : ℝ} (h : a*d-c*b ≠ 0)
    (hd : c*z+d ≠ 0) :
    let y := (a*z+b)/(c*z+d)
    a-y*c ≠ 0 ∧ (y*d-b)/(a-y*c) = z := by
  let y := (a*z+b)/(c*z+d)
  have he : y*(c*z+d) = a*z+b := div_mul_cancel₀ _ hd
  have hn : a-y*c ≠ 0 := by
    intro e
    apply h
    calc
      _ = (a-y*c)*(c*z+d)+c*(y*(c*z+d)-(a*z+b)) := by ring
      _ = 0 := by rw [e,he]; ring
  exact ⟨hn,(div_eq_iff hn).mpr (by change y*d-b=z*(a-y*c); linarith)⟩
end Stevic
