import Base
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Basic
namespace Synge
lemma normalized_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    iteratedDeriv n (f * g) 0 / (n.factorial : ℂ) =
      ∑ i ∈ Finset.range (n+1), (iteratedDeriv i f 0 / (i.factorial : ℂ)) *
        (iteratedDeriv (n-i) g 0 / ((n-i).factorial : ℂ)) := by
  rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,div_eq_mul_inv,Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have e : (n.choose i : ℂ) * i.factorial * (n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have nz (j : ℕ) : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  rw [div_mul_div_comm,div_eq_div_iff (nz n) (mul_ne_zero (nz i) (nz (n-i))),← e]
  ring
end Synge
