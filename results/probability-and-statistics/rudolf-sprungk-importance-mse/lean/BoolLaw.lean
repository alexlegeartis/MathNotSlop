import Bernoulli
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
open Finset
namespace RS
noncomputable def wt (q : ℝ) (b : Bool) : ℝ := if b then q else 1-q
noncomputable def inc (q : ℝ) (b : Bool) : ℝ := (if b then 1 else 0)-q
lemma run_law (q : ℝ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    run q f n x = ∑ w : Fin n → Bool, (∏ i, wt q (w i)) * f (x + ∑ i, inc q (w i)) := by
  induction n generalizing x with
  | zero => simp [run]
  | succ n ih =>
    rw [run, ih, ih, ← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool, Finset.mul_sum, Finset.mul_sum]
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.consEquiv_apply,
      Fin.cons_zero, Fin.cons_succ, wt, inc, Bool.false_eq_true, if_false, if_true,
      zero_sub, ← add_assoc, ← sub_eq_add_neg, ← mul_assoc]
    all_goals simp only [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
end RS
