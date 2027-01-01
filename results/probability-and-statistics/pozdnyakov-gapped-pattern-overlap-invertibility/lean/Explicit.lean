import Base
open Finset
namespace Poz
variable {A : Type*} [DecidableEq A]
lemma pay_prod (π : A → ℝ) (w T : List (Option A)) (h : w.length ≤ T.length) :
    pay π w T = ∏ j ∈ range w.length, delta π (w[j]?.getD none) (T[j]?.getD none) := by
  induction w generalizing T with
  | nil => simp [pay]
  | cons u w ih =>
    cases T with
    | nil => simp at h
    | cons v T =>
      rw [pay, List.length_cons, prod_range_succ', ih T (Nat.le_of_succ_le_succ h)]
      simp [mul_comm]
lemma overlap_expand (π : A → ℝ) (α : ℝ) (T E : List (Option A)) :
    overlap π α T E = ∑ i ∈ range (min E.length T.length),
      (α⁻¹)^i * pay π (E.drop (E.length-(i+1))) T := by
  induction E with
  | nil => simp [overlap]
  | cons u w ih =>
    rw [overlap, ih, List.length_cons]
    by_cases h : w.length < T.length
    · rw [min_eq_left (Nat.succ_le_of_lt h),sum_range_succ,min_eq_left h.le]
      simp only [Nat.sub_self,List.drop_zero]
      rw [add_comm]
      congr 1
      apply sum_congr rfl
      intro i hi
      have e := mem_range.mp hi
      rw [show w.length+1-(i+1) = (w.length-(i+1))+1 by omega,List.drop_succ_cons]
    · have h' : T.length < (u::w).length := by simp only [List.length_cons]; omega
      rw [pay_zero_of_length π h',mul_zero,zero_add,min_eq_right (not_lt.mp h),
        min_eq_right (by omega : T.length ≤ w.length+1)]
      apply sum_congr rfl
      intro i hi
      have e := mem_range.mp hi
      rw [show w.length+1-(i+1) = (w.length-(i+1))+1 by omega,List.drop_succ_cons]
end Poz

namespace Poz
variable {A:Type*} [DecidableEq A]
/-- The actual sum and product of Remark 4.2 and §6. The summation variable
is zero-based, so i+1 is overlap length and (α⁻¹)^i=α^(1−(i+1)). -/
theorem overlap_formula (π:A→ℝ) (α:ℝ) (T E:List (Option A)) :
    overlap π α T E = ∑ i ∈ Finset.range (min E.length T.length), (α⁻¹)^i *
      ∏ j ∈ Finset.range (i+1), delta π ((E.drop (E.length-(i+1)))[j]?.getD none) (T[j]?.getD none) := by
  rw [overlap_expand]
  apply Finset.sum_congr rfl
  intro i hi
  have h:=Finset.mem_range.mp hi
  have he:i+1≤E.length:=by omega
  have ht:i+1≤T.length:=by omega
  have hl:(E.drop (E.length-(i+1))).length=i+1:=by simp; omega
  rw [pay_prod π _ _ (by rw [hl]; exact ht),hl]
end Poz
