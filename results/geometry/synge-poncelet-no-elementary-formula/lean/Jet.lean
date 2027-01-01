import Mathlib.Tactic.Choose
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.Ring
open Polynomial
namespace Synge
variable {K : Type*} [Field K]
theorem quotient_jet (p q : ℕ → K[X]) (F : ℕ → K → K) (S : Set K)
    (h : ∀ n x, x ∈ S → (q 0).eval x ≠ 0 →
      F n x * (q 0).eval x + (∑ i ∈ Finset.range n, F i x * (q (n-i)).eval x) =
        (p n).eval x) (n : ℕ) :
    ∃ A : K[X], ∀ x ∈ S, (q 0).eval x ≠ 0 →
      F n x * ((q 0).eval x)^(n+1) = A.eval x := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have ex : ∀ i : ℕ, ∃ A : K[X], i < n → ∀ x ∈ S, (q 0).eval x ≠ 0 →
        F i x * ((q 0).eval x)^(i+1) = A.eval x := by
      intro i
      by_cases hi : i < n
      · obtain ⟨A,hA⟩ := ih i hi
        exact ⟨A, fun _ => hA⟩
      exact ⟨0,fun h' => (hi h').elim⟩
    choose A hA using ex
    refine ⟨p n * q 0 ^ n - ∑ i ∈ Finset.range n,
      A i * q (n-i) * q 0 ^ (n-(i+1)), ?_⟩
    intro x hx hq
    rw [eval_sub,eval_mul,eval_pow,eval_finsetSum,← h n x hx hq,add_mul,
      Finset.sum_mul]
    have he : (∑ i ∈ Finset.range n, F i x * (q (n-i)).eval x * (q 0).eval x ^ n) =
        ∑ i ∈ Finset.range n, (A i * q (n-i) * q 0 ^ (n-(i+1))).eval x := by
      apply Finset.sum_congr rfl
      intro i hi
      have hn := Finset.mem_range.mp hi
      rw [eval_mul,eval_mul,eval_pow,← hA i hn x hx hq]
      have hp : (q 0).eval x ^ n =
          (q 0).eval x ^ (i+1) * (q 0).eval x ^ (n-(i+1)) := by
        rw [← pow_add,Nat.add_sub_of_le hn]
      rw [hp]
      ring
    rw [he,add_sub_cancel_right,pow_succ]
    ring
end Synge
