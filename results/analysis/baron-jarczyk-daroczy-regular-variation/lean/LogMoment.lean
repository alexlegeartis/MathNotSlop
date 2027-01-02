import Base
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
open Finset
namespace Dar
private lemma drift_step {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    (x/u-x/(u+1))*Real.log ((u+1)/x) ≤
      x/u*(Real.log (u/x)+1+1/u)-x/(u+1)*(Real.log ((u+1)/x)+1+1/(u+1)) := by
  have hl : Real.log ((u+1)/x) - Real.log (u/x) ≤ 1/u := by
    rw [← Real.log_div (by positivity) (by positivity),div_div_div_cancel_right₀ hx.ne']
    exact (Real.log_le_sub_one_of_pos (by positivity : 0 < (u+1)/u)).trans (le_of_eq (by field_simp; ring))
  have ht : x/u*(1/u) ≤ x/u*(1+1/u)-x/(u+1)*(1+1/(u+1)) := by
    have e : x/u*(1+1/u)-x/(u+1)*(1+1/(u+1))-x/u*(1/u) = x/(u*(u+1)^2) := by
      field_simp; ring
    apply sub_nonneg.mp; rw [e]; positivity
  linarith only [ht,mul_le_mul_of_nonneg_left hl (div_nonneg hx.le hu.le)]
lemma wt_log {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ => wt x n * Real.log ((x+(n:ℝ)+1)/x)) ∧
    (∑' n : ℕ, wt x n * Real.log ((x+(n:ℝ)+1)/x)) ≤ 1+1/x := by
  let F := fun n : ℕ => wt x n * Real.log ((x+(n:ℝ)+1)/x)
  let P := fun n : ℕ => x/(x+n)*(Real.log ((x+n)/x)+1+1/(x+n))
  have hf (n : ℕ) : 0 ≤ F n := mul_nonneg (wt_nonneg hx n)
    (Real.log_nonneg ((one_le_div hx).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])))
  have hp (n : ℕ) : 0 ≤ P n := by
    have hl := Real.log_nonneg ((one_le_div hx).mpr
      (show x ≤ x+(n:ℝ) from le_add_of_nonneg_right (Nat.cast_nonneg _)))
    unfold P; positivity
  have h (N : ℕ) : ∑ n ∈ range N, F n ≤ 1+1/x := by
    calc
      _ ≤ ∑ n ∈ range N, (P n - P (n+1)) := by
        refine sum_le_sum fun n _ => ?_
        simpa only [F,P,wt,Nat.cast_add,Nat.cast_one,← add_assoc] using
          (drift_step hx (by positivity : 0 < x+(n:ℝ)))
      _ = P 0 - P N := by rw [sum_range_sub']
      _ ≤ _ := by
        have e : P 0 = 1+1/x := by simp [P,hx.ne']
        rw [e]; exact sub_le_self _ (hp N)
  exact ⟨summable_of_sum_range_le hf h,Real.tsum_le_of_sum_range_le hf h⟩
end Dar
