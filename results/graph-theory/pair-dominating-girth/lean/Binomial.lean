import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
open scoped BigOperators
namespace PDG

/-- A coarse integer entropy bound from a single binomial summand.
No asymptotic or external numerical estimate is required. -/
theorem choose_bound (m a B:ℕ) (hB:0<B) (hm:m≤B*a):
    m.choose a≤(4*B)^a:=by
  by_cases ha:a≤m
  · have hb:(0:ℝ)<B:=by exact_mod_cast hB
    let t:ℝ:=1/(B:ℝ)
    have ht:0<t:=by dsimp [t];positivity
    have H₁:((m.choose a:ℕ):ℝ)*t^a≤(t+1)^m:=by
      rw [add_pow]
      have L:=Finset.single_le_sum
        (f:=fun i:ℕ=> t^i*(1:ℝ)^(m-i)*(m.choose i:ℝ))
        (fun i hi=>by positivity) (Finset.mem_range.mpr (by omega : a<m+1))
      simpa [mul_comm] using L
    have Hm:(m:ℝ)≤(B:ℝ)*(a:ℝ):=by exact_mod_cast hm
    have H₂:(m:ℝ)*t≤(a:ℝ):=by
      dsimp [t]
      rw [mul_one_div]
      exact (div_le_iff₀ hb).mpr (by simpa [mul_comm] using Hm)
    have H₃:(t+1)^m≤(4:ℝ)^a:=calc
      _≤(Real.exp t)^m:=pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp t) _
      _=Real.exp ((m:ℝ)*t):=(Real.exp_nat_mul t m).symm
      _≤Real.exp (a:ℝ):=Real.exp_le_exp.mpr H₂
      _=(Real.exp 1)^a:=by rw [←Real.exp_nat_mul];simp
      _≤(4:ℝ)^a:=pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_three]) _
    have H:=H₁.trans H₃
    dsimp [t] at H
    rw [one_div_pow, mul_one_div] at H
    have F:= (div_le_iff₀ (pow_pos hb a)).mp H
    rw [←mul_pow] at F
    exact_mod_cast F
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _
end PDG
