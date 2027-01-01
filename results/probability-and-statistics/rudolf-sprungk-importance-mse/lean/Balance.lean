import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Finset
namespace RS
noncomputable section
variable {S : Type*} [Fintype S] [DecidableEq S]
def accepted (p q : S → ℝ) (x y : S) := min (q y) (p y * q x / p x)
def transMH (p q : S → ℝ) (x y : S) :=
  if y = x then 1 - ∑ z ∈ univ.erase x, accepted p q x z else accepted p q x y
lemma rowMH (p q : S → ℝ) (x : S) : ∑ y, transMH p q x y = 1 := by
  rw [← sum_erase_add univ _ (mem_univ x)]
  have he : ∑ y ∈ univ.erase x, transMH p q x y =
      ∑ y ∈ univ.erase x, accepted p q x y :=
    sum_congr rfl fun y hy => if_neg (mem_erase.mp hy).1
  rw [he, transMH, if_pos rfl]; ring
lemma posMH (p q : S → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 ≤ q i)
    (hs : ∑ i, q i = 1) (x y : S) : 0 ≤ transMH p q x y := by
  unfold transMH
  split
  · apply sub_nonneg.mpr
    refine (sum_le_sum (s := univ.erase x) (g := q) fun z _ => min_le_left _ _).trans ?_
    have he := sum_erase_add univ q (mem_univ x)
    linarith [hq x]
  · exact le_min (hq y) (div_nonneg (mul_nonneg (hp y).le (hq x)) (hp x).le)
lemma balanceMH (p q : S → ℝ) (hp : ∀ i, 0 < p i) (x y : S) :
    p x * transMH p q x y = p y * transMH p q y x := by
  by_cases h : y = x
  · subst y; rfl
  simp only [transMH, if_neg h, if_neg (Ne.symm h), accepted]
  rw [mul_min_of_nonneg _ _ (hp x).le, mul_min_of_nonneg _ _ (hp y).le, min_comm]
  congr 1 <;> field_simp [ne_of_gt (hp x), ne_of_gt (hp y)] <;> ring
lemma stationaryMH (p q : S → ℝ) (hp : ∀ i, 0 < p i) (y : S) :
    ∑ x, p x * transMH p q x y = p y := by
  rw [sum_congr rfl (fun x (_ : x ∈ (univ : Finset S)) => balanceMH p q hp x y)]
  rw [← mul_sum, rowMH, mul_one]
end
end RS
