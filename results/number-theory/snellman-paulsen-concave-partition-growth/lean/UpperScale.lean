import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic
open Real Filter
namespace SPScale
def bands (n : ℕ) : ℕ := 2*(Nat.log 2 n+1)+1

lemma upper_aux {n : ℕ} (hn : 4 ≤ n) :
    1 ≤ log n ∧ (bands n:ℝ) ≤ 7 * log n ∧ log ((n:ℝ)+1) ≤ 2*log n := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1 ≤ log n := by
    have H := log_le_log (by norm_num : (0:ℝ)<2^2) (by linarith : (2:ℝ)^2 ≤ n)
    rw [log_pow] at H
    push_cast at H
    linarith [log_two_gt_d9]
  have ht := log_le_log (by positivity : (0:ℝ) < 2^(Nat.log 2 n))
    (show (2:ℝ)^(Nat.log 2 n) ≤ n by exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega))
  rw [log_pow] at ht
  refine ⟨hl,?_,?_⟩
  · unfold bands
    push_cast
    linarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n))]
  · have H := log_le_log (show (0:ℝ)<n+1 by positivity)
      (show (n:ℝ)+1 ≤ (n:ℝ)^2 by nlinarith)
    rw [log_pow] at H
    simpa using H

lemma log_sq_small {x : ℝ} (hx : 1 ≤ x) :
    (log x)^2 ≤ 36 * x^(1/3:ℝ) := by
  have h := Real.log_le_rpow_div (show 0 ≤ x by linarith) (by norm_num : (0:ℝ)<1/6)
  have he : x^(1/3:ℝ) = (x^(1/6:ℝ))^2 := by
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ x)]
    norm_num
  rw [he]
  have H := pow_le_pow_left₀ (log_nonneg hx) h 2
  exact H.trans_eq (by ring)

lemma upper {n : ℕ} (hn : 4 ≤ n) (C : ℝ) (hC : 0 ≤ C) :
    2 * (bands n:ℝ) * log ((n:ℝ)+1) + C * (bands n:ℝ)^(2/3:ℝ) * (3*(n:ℝ))^(1/3:ℝ) ≤
    (1008 + C * 7^(2/3:ℝ) * 3^(1/3:ℝ)) * ((n:ℝ)^(1/3:ℝ) * log n ^ (2/3:ℝ)) := by
  obtain ⟨hl,hm,hl'⟩ := upper_aux hn
  have hx : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h0 := Real.log_nonneg hx
  have h1 := Real.one_le_rpow hl (by norm_num : (0:ℝ) ≤ 2/3)
  have h2 : 2 * (bands n:ℝ) * log ((n:ℝ)+1) ≤
      1008 * ((n:ℝ)^(1/3:ℝ) * log n ^ (2/3:ℝ)) := by
    calc
      _ ≤ 2 * (7*log n) * (2*log n) := by gcongr; exact Real.log_nonneg (by linarith)
      _ = 28 * (log n)^2 := by ring
      _ ≤ 28 * (36 * (n:ℝ)^(1/3:ℝ)) := by gcongr; exact log_sq_small hx
      _ = 1008 * ((n:ℝ)^(1/3:ℝ) * 1) := by ring
      _ ≤ _ := by gcongr
  rw [add_mul]
  refine add_le_add h2 ?_
  calc
    _ ≤ C * (7 * log n)^(2/3:ℝ) * (3*(n:ℝ))^(1/3:ℝ) := by gcongr
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 7) h0,
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (Nat.cast_nonneg n)]
      ring
end SPScale
