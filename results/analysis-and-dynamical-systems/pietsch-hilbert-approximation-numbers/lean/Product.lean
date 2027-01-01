import Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Pietsch
noncomputable section
open scoped BigOperators
universe u

variable {𝕜 : Type u} [RCLike 𝕜]
variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

lemma factor_nonneg (n : ℕ) : 0 ≤ factor n := by unfold factor; positivity

lemma factor_telescopes (n : ℕ) :
    (n:ℝ)^n * factor n = ((n:ℝ)+1)^(n+1) := by
  cases n with
  | zero=>norm_num [factor]
  | succ n=>
    unfold factor
    have H : ((n.succ : ℕ):ℝ)^n.succ ≠ 0 := by positivity
    field_simp [H]

lemma factor_le_exp (n : ℕ) : factor n ≤ Real.exp 1*((n:ℝ)+1) := by
  cases n with
  | zero=>
    simp [factor]

  | succ n=>
    let k : ℕ := n+1
    have kpos : 0<(k:ℝ) := by dsimp [k];positivity
    have hk : (k : ℝ) ≠ 0 := kpos.ne'
    change ((k:ℝ)+1)^(k+1)/(k:ℝ)^k ≤ Real.exp 1*((k:ℝ)+1)
    have E : ((k:ℝ)+1)/(k:ℝ) ≤ Real.exp (1/(k:ℝ)) := by
      rw [add_div,div_self hk]
      linarith [Real.add_one_le_exp (1/(k:ℝ))]
    have Q := pow_le_pow_left₀ (show 0≤((k:ℝ)+1)/(k:ℝ) by positivity) E k
    rw [←Real.exp_nat_mul,mul_one_div_cancel hk] at Q
    calc
      _=(((k:ℝ)+1)/(k:ℝ))^k*((k:ℝ)+1) := by rw [div_pow,pow_succ];ring
      _≤_:=mul_le_mul_of_nonneg_right Q (by positivity)

theorem app_le_linear_hilb (S : X →L[𝕜] Y) (H : UllrichBound S) (n : ℕ) :
    app S n ≤ Real.exp 1*((n:ℝ)+1)*hilb S n :=
  (H n).trans (mul_le_mul_of_nonneg_right (factor_le_exp n) (hilb_nonneg S n))

theorem hilb_zero_eq_norm (S : X →L[𝕜] Y) (H : UllrichBound S) :
    hilb S 0 = ‖S‖ := by
  refine le_antisymm (hilb_le_norm S 0) ?_
  simpa [factor,app_zero_index] using H 0

/-- The exact n^n product inequality, obtained independently as a
telescoping consequence of the earlier, stronger pointwise theorem.
For j=1,…,n the zero-based index is j−1. -/
theorem product_comparison (S : X →L[𝕜] Y) (H : UllrichBound S) (n : ℕ) :
    (∏ i ∈ Finset.range n, app S i) ≤ (n:ℝ)^n*(∏ i ∈ Finset.range n, hilb S i) := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Finset.prod_range_succ,Finset.prod_range_succ]
    have P:0≤∏ i∈Finset.range n,hilb S i:=Finset.prod_nonneg (fun _ _=>hilb_nonneg _ _)
    have A:0≤app S n:=app_nonneg _ _
    have B:0≤(n:ℝ)^n*(∏ i∈Finset.range n,hilb S i):=mul_nonneg (by positivity) P
    calc
      _≤((n:ℝ)^n*(∏ i∈Finset.range n,hilb S i))*(factor n*hilb S n):=mul_le_mul ih (H n) A B
      _=((n:ℝ)^n*factor n)*((∏ i∈Finset.range n,hilb S i)*hilb S n):=by ring
      _=_:=by rw [factor_telescopes];norm_cast

def gm (h : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∏ i∈Finset.range n,h i) ^ ((n:ℝ)⁻¹)

theorem geometric_mean_bound (S : X →L[𝕜] Y) (H : UllrichBound S) {n : ℕ} (hn : 0<n) :
    app S (n-1) ≤ (n:ℝ)*gm (hilb S) n := by
  have P:0≤∏ i∈Finset.range n,hilb S i:=Finset.prod_nonneg (fun _ _=>hilb_nonneg _ _)
  have A:0≤app S (n-1):=app_nonneg _ _
  have K:(app S (n-1))^n≤∏ i∈Finset.range n,app S i:=by
    calc
      _=∏ i∈Finset.range n,app S (n-1):=by simp
      _≤_:=?_
    apply Finset.prod_le_prod (fun _ _=>A)
    intro i hi
    exact app_antitone S (by have:=Finset.mem_range.mp hi;omega)
  have D:=K.trans (product_comparison S H n)
  have D': ((app S (n-1))^n)^((n:ℝ)⁻¹) ≤
      ((n:ℝ)^n*(∏ i∈Finset.range n,hilb S i))^((n:ℝ)⁻¹):=
    Real.rpow_le_rpow (pow_nonneg A _) D (by positivity)
  rw [Real.pow_rpow_inv_natCast A hn.ne',Real.mul_rpow (by positivity) P,
    Real.pow_rpow_inv_natCast (Nat.cast_nonneg n) hn.ne'] at D'
  exact D'

end
end Pietsch
