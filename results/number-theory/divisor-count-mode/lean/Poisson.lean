import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
open Real
lemma poissonStirling {k : ℕ} (hk : 0 < k) {L S : ℝ} (hL : 0 < L)
    (hs : (k.factorial : ℝ) = S * (k:ℝ)^k * exp (-(k:ℝ))) :
    exp (-L)*L^k/(k.factorial:ℝ) =
      exp ((k:ℝ)-L+(k:ℝ)*log (L/(k:ℝ))) / S := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  rw [hs,exp_add,exp_nat_mul,exp_log (div_pos hL hp),div_pow,exp_sub,exp_neg,exp_neg]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring
