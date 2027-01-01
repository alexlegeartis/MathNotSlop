import Moments
namespace Lauritzen
open Finset
lemma moment_step (p n : ℕ) {q : ℝ} (hq : 0 ≤ q)
    (diff : ∀ x : ℝ, 0 ≤ x → (x+1)^(p+1) - x^(p+1) ≤ (p+1:ℝ)*(x+1)^p) :
    (1-q)*moment (p+1) q 0 n ≤ (p+1:ℝ)*moment p q 0 n := by
  suffices hh : (1-q)*moment (p+1) q 0 n + (n:ℝ)^(p+1)*q^(n+1)
      ≤ (p+1:ℝ)*moment p q 0 n by
    exact le_trans (le_add_of_nonneg_right (by positivity)) hh
  induction n with
  | zero => simp [moment]
  | succ n ih =>
    have hd := mul_le_mul_of_nonneg_right (diff n (by positivity)) (pow_nonneg hq (n+1))
    have step (k : ℕ) : moment k q 0 (n+1) =
        moment k q 0 n + ((n:ℝ)+1)^k*q^(n+1) := by
      simp [moment, Nat.Ico_zero_eq_range, sum_range_succ]
    rw [step, step, Nat.cast_succ, pow_succ q (n+1)]
    linarith only [ih,hd]
lemma step3 (n : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    (1-q)*moment 3 q 0 n ≤ 3*moment 2 q 0 n := by
  have hh := moment_step 2 n hq (by intro x hx; norm_num; nlinarith)
  norm_num at hh
  exact hh
end Lauritzen
