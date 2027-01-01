import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace CompactChain
theorem weight_mass : HasSum (fun l : ℕ => 1 / (6 * (2:ℝ)^(l/3))) 1 := by
  have hh : HasSum (fun k : ℕ => (1/2:ℝ)^k) 2 := by
    simpa using (show HasSum (fun k : ℕ => (1/2:ℝ)^k) 2 by
      convert hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
        (show (1:ℝ)/2 < 1 by norm_num) using 1
      norm_num)
  have hc : HasSum (fun _ : Fin 3 => (1/6:ℝ)) (1/2) := by
    convert hasSum_fintype (fun _ : Fin 3 => (1/6:ℝ)) using 1
    norm_num
  have h := hh.mul hc (hh.summable.mul_of_nonneg hc.summable (fun k => by positivity)
    (fun _ => by norm_num))
  have H := (Nat.divModEquiv 3).hasSum_iff.mpr h
  rw [show (2:ℝ)*(1/2)=1 by norm_num] at H
  refine H.congr_fun ?_
  intro l
  symm
  change (1/2:ℝ)^(l/3) * (1/6) = 1/(6*2^(l/3))
  rw [div_pow,one_pow]
  ring

theorem tail_mass (k : ℕ) :
    HasSum (fun l : ℕ => 1/(6*(2:ℝ)^((l+3*k)/3))) ((1/2:ℝ)^k) := by
  have h := weight_mass.mul_left ((1/2:ℝ)^k)
  rw [mul_one] at h
  refine h.congr_fun ?_
  intro l
  rw [show (l+3*k)/3=l/3+k by omega,pow_add,div_pow,one_pow]
  ring
end CompactChain
