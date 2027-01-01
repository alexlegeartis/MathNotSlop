import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace BKV

-- Expectation only needs to be linear on degree <= 4; no global
-- integrability assumption on arbitrary real functions.
theorem fisher_moments (g : ℝ) (hg : g ≠ 0)
    (E : (ℝ → ℝ) → ℝ)
    (mom : ∀ a b c d e : ℝ,
      E (fun x => a + b*x + c*x^2 + d*x^3 + e*x^4) =
      a + b*(2/g) + c*(6/g^2) + d*(24/g^3) + e*(120/g^4)) :
    E (fun x => 2/g-x) = 0 ∧
    E (fun x => -1/g^2+x^2/6) = 0 ∧
    E (fun x => (2/g-x)^2) = 2/g^2 ∧
    E (fun x => (2/g-x)*(-1/g^2+x^2/6)) = -2/g^3 ∧
    E (fun x => (-1/g^2+x^2/6)^2) = 7/(3*g^4) ∧
    E (fun _ => 2/g^2) = 2/g^2 ∧
    E (fun _ => -2/g^3) = -2/g^3 ∧
    E (fun x => 1/g^4+x^4/90) = 7/(3*g^4) := by
  have calcE (f : ℝ → ℝ) (a b c d e y : ℝ)
      (hf : ∀ x, f x = a+b*x+c*x^2+d*x^3+e*x^4)
      (hy : a+b*(2/g)+c*(6/g^2)+d*(24/g^3)+e*(120/g^4) = y) :
      E f = y := by
    rw [funext hf, mom]
    exact hy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply calcE _ (2/g) (-1) 0 0 0 <;> first | (intro x; ring) | (ring)
  · apply calcE _ (-1/g^2) 0 (1/6) 0 0 <;> first | (intro x; ring) | (ring)
  · apply calcE _ (4/g^2) (-4/g) 1 0 0 <;> first | (intro x; field_simp <;> ring) | (field_simp <;> ring)
  · apply calcE _ (-2/g^3) (1/g^2) (1/(3*g)) (-1/6) 0 <;> first | (intro x; field_simp <;> ring) | (field_simp <;> ring)
  · apply calcE _ (1/g^4) 0 (-1/(3*g^2)) 0 (1/36) <;> first | (intro x; field_simp <;> ring) | (field_simp <;> ring)
  · apply calcE _ (2/g^2) 0 0 0 0 <;> first | (intro x; ring) | (ring)
  · apply calcE _ (-2/g^3) 0 0 0 0 <;> first | (intro x; ring) | (ring)
  · apply calcE _ (1/g^4) 0 0 0 (1/90) <;> first | (intro x; ring) | (field_simp <;> ring)

theorem tie_boundary_iff (m s h : ℝ) (hn : 0 ≤ h)
    (strict_support : h > 0 → 0 < (s/6-m^2/4)*h)
    (right_derivative : h = 0 → s/6-m^2/4 ≤ 0) :
    h = 0 ↔ s ≤ 3/2*m^2 := by
  constructor
  · intro he; linarith [right_derivative he]
  · intro hs
    by_contra he
    have hu : s/6-m^2/4 ≤ 0 := by linarith
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hu hn))
      (strict_support (lt_of_le_of_ne hn (Ne.symm he)))
end BKV
