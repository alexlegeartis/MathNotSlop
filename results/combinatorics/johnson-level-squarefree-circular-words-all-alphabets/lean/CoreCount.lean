import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
namespace Johnson
lemma ternary_bounds (f : Fin 3 → ℕ) (q s : ℕ) (hs : s ≤ 3)
    (ht : ∑ i, f i = 3*q+s) (hl : ∀ i j, f i ≤ f j + 1) (i : Fin 3) :
    q ≤ f i ∧ f i ≤ q+1 := by
  rw [Fin.sum_univ_three] at ht
  have a := hl i 0
  have b := hl i 1
  have c := hl i 2
  have d := hl 0 i
  have e := hl 1 i
  have g := hl 2 i
  have hi : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> decide
  rcases hi with rfl|rfl|rfl <;> omega
end Johnson
