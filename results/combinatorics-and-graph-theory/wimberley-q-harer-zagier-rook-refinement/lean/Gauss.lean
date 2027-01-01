import Formula
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators
namespace WQ
open Polynomial
noncomputable def gaussP : ℕ → ℕ → Polynomial ℝ
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => gaussP n k + X^(k+1)*gaussP n (k+1)
lemma qadd (q : ℝ) (n k : ℕ) (hk : k ≤ n) :
    qnum q (k+1) + q^(k+1)*qnum q (n-k) = qnum q (n+1) := by
  unfold qnum
  conv_rhs => rw [show n+1=k+1+(n-k) by omega,pow_add]
  ring
set_option maxHeartbeats 800000 in
lemma gaussP_eval {q : ℝ} (hq : 0 < q) (hu : q < 1) (n k : ℕ) :
    eval q (gaussP n k) = if k≤n then qfac q n/(qfac q k*qfac q (n-k)) else 0 := by
  have f0 : qfac q 0 = 1 := by simp [qfac]
  induction n generalizing k with
  | zero => cases k <;> simp [gaussP,f0]
  | succ n ih =>
    cases k with
    | zero => simp [gaussP,f0,div_self (fp hq hu _).ne']
    | succ k =>
      rw [gaussP,eval_add,eval_mul,eval_pow,eval_X,ih,ih]
      rcases lt_trichotomy k n with h|h|h
      · rw [if_pos h.le, if_pos (show k+1≤n by omega), if_pos (Nat.succ_le_succ h.le),Nat.succ_sub_succ_eq_sub]
        have he : qfac q (n-k) = qfac q (n-(k+1))*qnum q (n-k) := by
          have ht : n-(k+1)+1=n-k := by omega
          simpa only [ht] using fs q (n-(k+1))
        have hf := fp hq hu k
        have hg := fp hq hu (n-(k+1))
        have hp := qp hq hu (Nat.succ_pos k)
        have hr := qp hq hu (show 0 < n-k by omega)
        rw [fs q (n),fs q k,he,← qadd q n k h.le]
        field_simp
        <;> ring
      · subst k
        simp [f0,div_self (fp hq hu n).ne',div_self (fp hq hu (n+1)).ne']
      · rw [if_neg (by omega : ¬ k ≤ n), if_neg (by omega : ¬ k+1 ≤ n),
          if_neg (by omega : ¬ k+1 ≤ n+1)]
        ring
end WQ
