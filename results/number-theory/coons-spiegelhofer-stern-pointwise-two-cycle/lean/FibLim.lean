import Base
import Mathlib.Analysis.SpecificLimits.Normed
open Filter Topology
namespace CSS
theorem fib_pos (n : ℕ) : 0 < (Nat.fib (n+2) : ℝ) := by
  exact_mod_cast (Nat.fib_pos.mpr (by omega : 0 < n+2))
theorem fib_lim_pos : 0 < phi^2 / Real.sqrt 5 := by
  have := phi_pos
  positivity
theorem fib_limit : Tendsto (fun n : ℕ => (Nat.fib (n+2) : ℝ) / phi^n) atTop
    (𝓝 (phi^2 / Real.sqrt 5)) := by
  have hp := phi_pos
  have h : |Real.goldenConj / phi| < 1 := by
    rw [abs_div,abs_of_pos hp,abs_of_neg Real.goldenConj_neg,div_lt_iff₀ hp]
    linarith [phi_one,Real.neg_one_lt_goldenConj]
  have ht := tendsto_pow_atTop_nhds_zero_of_abs_lt_one h
  have lim : Tendsto (fun n : ℕ =>
      (phi^2 - (Real.goldenConj / phi)^n * Real.goldenConj^2) / Real.sqrt 5)
      atTop (𝓝 (phi^2 / Real.sqrt 5)) := by
    simpa only [zero_mul,sub_zero] using ((tendsto_const_nhds (x := phi^2)).sub
      (ht.mul_const (Real.goldenConj^2))).div_const (Real.sqrt 5)
  refine lim.congr' (Eventually.of_forall fun n => ?_)
  change (phi^2 - (Real.goldenConj / phi)^n * Real.goldenConj^2) / Real.sqrt 5 =
    (Nat.fib (n+2):ℝ) / phi^n
  rw [Real.coe_fib_eq,pow_add,pow_add,div_pow Real.goldenConj phi n]
  change (phi^2 - Real.goldenConj^n / phi^n * Real.goldenConj^2) / Real.sqrt 5 =
    (phi^n * phi^2 - Real.goldenConj^n * Real.goldenConj^2) / Real.sqrt 5 / phi^n
  field_simp [hp.ne']
  <;> ring
end CSS
