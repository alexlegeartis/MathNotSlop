import Formula
namespace WQ
open Finset
noncomputable section
def oddFac (q : ℝ) (n : ℕ) := ∏ i ∈ range n, qnum q (2*i+1)
lemma split_fac (q : ℝ) (n : ℕ) :
    qfac q (2*n) = oddFac q n * qfac q n * T q n := by
  rw [mul_assoc, ← even_eq]
  unfold oddFac evenFac
  induction n with
  | zero => simp [qfac]
  | succ n ih =>
    rw [prod_range_succ,prod_range_succ,show 2*(n+1)=2*n+1+1 by omega,fs,fs,ih]
    ring
lemma T_shift (q : ℝ) (n k : ℕ) :
    T q (n+k) = T q n * ∏ i ∈ range k, (1+q^(n+i+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,ts,ih,prod_range_succ]
    ring
set_option maxHeartbeats 800000 in
lemma square {q : ℝ} (hq : 0 < q) (hu : q < 1) (n k : ℕ) (hk : k ≤ n) :
    F q k (n-k) k = oddFac q n / qfac q k *
      (qfac q n / (qfac q k * qfac q (n-k))) *
      ∏ i ∈ range k, (1+q^(n+i+1)) := by
  unfold F
  rw [show k+2*(n-k)+k=2*n by omega, Nat.add_sub_of_le hk, Nat.sub_add_cancel hk,
    split_fac, even_eq, T_shift q n k]
  have h := Tp hq n
  have h' := Tp hq (n-k)
  have f := fp hq hu k
  have f' := fp hq hu (n-k)
  field_simp
  <;> ring
end
end WQ
