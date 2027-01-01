import Local
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open scoped BigOperators Topology
open Filter Finset

namespace LS

def invSquare : ℕ →*₀ ℝ where
  toFun n := 1/(n:ℝ)^2
  map_zero' := by norm_num
  map_one' := by norm_num
  map_mul' m n := by
    push_cast
    rw [mul_pow, one_div, one_div, one_div, mul_inv_rev, mul_comm]

theorem invSquare_apply (n : ℕ) : invSquare n = 1/(n:ℝ)^2 := rfl

theorem invSquare_norm_summable : Summable (fun n : ℕ => ‖invSquare n‖) := by
  have h : Summable (fun n : ℕ => (1:ℝ)/(n:ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  apply h.congr
  intro n
  rw [invSquare_apply, Real.norm_of_nonneg (by positivity)]

-- Sole external analytic input if ZetaValues is not in the pinned cache:
-- classical Basel identity, exactly Mathlib.NumberTheory.ZetaValues.hasSum_zeta_two.
def Basel : Prop := HasSum (fun n : ℕ => (1:ℝ)/(n:ℝ)^2) (Real.pi^2/6)

theorem euler_at_two (basel : Basel) :
    (∏' p : Nat.Primes, low ((p.val:ℕ):ℝ)) = 6/Real.pi^2 := by
  have h := EulerProduct.eulerProduct_completely_multiplicative_hasProd invSquare_norm_summable
  have hsum : (∑' n : ℕ, invSquare n) = Real.pi^2/6 := by
    simpa only [invSquare_apply] using (show HasSum (fun n : ℕ => (1:ℝ)/(n:ℝ)^2)
      (Real.pi^2/6) from basel).tsum_eq
  rw [hsum] at h
  have h0 : Real.pi^2/6 ≠ 0 := by positivity
  have hInv := h.inv₀ h0
  have hProd : HasProd (fun p : Nat.Primes => low ((p.val:ℕ):ℝ))
      (Real.pi^2/6)⁻¹ := by
    simpa only [inv_inv, invSquare_apply, low] using hInv
  rw [hProd.tprod_eq]
  simp [div_eq_mul_inv, mul_comm]

end LS
