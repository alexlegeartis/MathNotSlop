import Mathlib.Tactic
import Mathlib.Data.Finset.Card
open Finset
namespace AlternatingBound
lemma diagSum {m : ℕ} (i : Fin m) (a b : ℝ) :
    (∑ k : Fin m, if i=k then a else b) = a + ((m:ℝ)-1)*b := by
  calc
    _ = ∑ k : Fin m, ((if i=k then a-b else 0)+b) := by
      apply sum_congr rfl
      intro k _
      split <;> ring
    _ = _ := by rw [sum_add_distrib]; simp; ring

lemma pairSum {m : ℕ} (a b c : ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
      if i=k then (if j=l then a else b) else (if j=l then b else c)) =
    (m:ℝ)^2*a+2*(m:ℝ)^2*((m:ℝ)-1)*b+(m:ℝ)^2*((m:ℝ)-1)^2*c := by
  have row (j i k : Fin m) :
      (∑ l : Fin m, if i=k then (if j=l then a else b) else (if j=l then b else c)) =
      if i=k then a+((m:ℝ)-1)*b else b+((m:ℝ)-1)*c := by
    by_cases h : i=k <;> simp only [h, if_true, if_false, diagSum]
  simp_rw [row, diagSum]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring
end AlternatingBound
