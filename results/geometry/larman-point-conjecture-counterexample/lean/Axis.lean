import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
namespace Larman
lemma axis_only {a b c : ℝ} (n : 2*a^2+b^2+c^2=1)
    (h8 : (-2*a*c)^2+(-2*b*c)^2=0)
    (h4 : c=0 → ((-2*a*b)^2+(1-2*b^2)^2)^2-1=0) :
    (a=0 ∧ b=0) ∨ (a=0 ∧ c=0) ∨ (b=0 ∧ c=0) := by
  by_cases hc : c=0
  · have m := h4 hc
    have t : (-2*a*b)^2+(1-2*b^2)^2=1 := by
      exact (sq_eq_one_iff.mp (sub_eq_zero.mp m)).resolve_right (by nlinarith [sq_nonneg (-2*a*b),sq_nonneg (1-2*b^2)])
    rw [hc] at n
    have ab : (a*b)^2=0 := by
      linear_combination b^2 * n - t/4
    have e : a*b=0 := by nlinarith only [ab]
    rcases mul_eq_zero.mp e with ha|hb
    · exact Or.inr (Or.inl ⟨ha,hc⟩)
    · exact Or.inr (Or.inr ⟨hb,hc⟩)
  · have ac : a*c=0 := by
      have H : (a*c)^2=0 := by nlinarith [sq_nonneg (-2*b*c),sq_nonneg (a*c)]
      nlinarith only [H]
    have bc : b*c=0 := by
      have H : (b*c)^2=0 := by nlinarith [sq_nonneg (-2*a*c),sq_nonneg (b*c)]
      nlinarith only [H]
    exact Or.inl ⟨(mul_eq_zero.mp ac).resolve_right hc,(mul_eq_zero.mp bc).resolve_right hc⟩
end Larman
