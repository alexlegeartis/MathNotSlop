import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Real.Basic
open scoped BigOperators
namespace OSP.Erdos413

def exactCounts {P J : Type*} [Fintype P] [DecidableEq J]
    (labels : P → Option J) (counts : J → ℕ) : Prop :=
  ∀ j, (Finset.univ.filter (fun p => labels p = some j)).card = counts j

open scoped Classical in
noncomputable def templates {P J : Type*} [Fintype P] [Fintype J] [DecidableEq J]
    (counts : J → ℕ) : Finset (P → Option J) := by
  classical
  exact Finset.univ.filter (fun f => exactCounts f counts)

open scoped Classical in
theorem template_partition {I P J : Type*} [Fintype P] [Fintype J] [DecidableEq J]
    (Q : Finset I) (actual : I → P → Option J) (counts : J → ℕ) :
    (((Q.filter (fun i => exactCounts (actual i) counts)).card : ℕ) : ℝ) =
      ∑ a ∈ templates counts, ((Q.filter (fun i => actual i = a)).card : ℝ) := by
  classical
  rw [← Finset.sum_boole]
  simp_rw [← Finset.sum_boole]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : exactCounts (actual i) counts
  · rw [if_pos h]
    symm
    calc
      _ = ∑ a ∈ templates counts, if a = actual i then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro a ha
        by_cases h' : a = actual i
        · rw [if_pos h', if_pos h'.symm]
        · rw [if_neg h', if_neg (Ne.symm h')]
      _ = (1:ℝ) := by simp [templates,h]
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro a ha
    apply if_neg
    intro he
    have hh : exactCounts a counts := (Finset.mem_filter.mp ha).2
    exact h (he.symm ▸ hh)

open scoped Classical in
theorem exact_vector_lower_from_templates {I P J : Type*}
    [Fintype P] [Fintype J] [DecidableEq J]
    (Q : Finset I) (actual : I → P → Option J) (counts : J → ℕ)
    (lower : (P → Option J) → ℝ)
    (h : ∀ a ∈ templates counts, lower a ≤ ((Q.filter (fun i => actual i = a)).card : ℝ)) :
    (∑ a ∈ templates counts, lower a) ≤
      ((Q.filter (fun i => exactCounts (actual i) counts)).card : ℝ) := by
  rw [template_partition Q actual counts]
  exact Finset.sum_le_sum h

#print axioms exact_vector_lower_from_templates
end OSP.Erdos413
