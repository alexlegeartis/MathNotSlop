import PolynomialResult
namespace WQ
open Polynomial Finset
lemma gauss_at_one (n k : ℕ) : eval (1:ℝ) (gaussP n k) = (n.choose k:ℝ) := by
  induction n generalizing k with
  | zero => cases k <;> simp [gaussP]
  | succ n ih =>
    cases k with
    | zero => simp [gaussP]
    | succ k => simp [gaussP,ih,Nat.choose_succ_succ]
lemma square_at_one (s n k : ℕ) :
    Wlit 1 n n s k = (∏ i ∈ range n, (2*(i:ℝ)+1)) *
      (s.choose k:ℝ) * (n.choose k:ℝ) * 2^k := by
  rw [← Wpoly_eval,square_polynomial]
  have hn (i : ℕ) : eval (1:ℝ) (qnumP i) = (i:ℝ) := by
    simp [qnumP,eval_finsetSum]
  simp only [squareTerm,oddP,eval_mul,eval_prod,eval_pow,eval_X,one_pow,one_mul,gauss_at_one,hn,eval_add,eval_one, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,prod_const,card_range]
  norm_num
lemma ordinary_count (s n k : ℕ) :
    ((literal n n s k).card : ℝ) = (∏ i ∈ range n, (2*(i:ℝ)+1)) *
      (s.choose k:ℝ) * (n.choose k:ℝ) * 2^k := by
  have H := square_at_one s n k
  simpa [Wlit] using H
end WQ
