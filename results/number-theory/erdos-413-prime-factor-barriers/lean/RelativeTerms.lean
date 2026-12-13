import QNormalize
open scoped BigOperators
namespace BalancedPrimeMass

theorem product_one_le (s : Finset ℕ) (hs : ∀ p∈s, Nat.Prime p) :
    1 ≤ tiltedProduct s (-1) := by
  unfold tiltedProduct
  simp_rw [Real.rpow_neg_one]
  apply Finset.one_le_prod
  intro p hp
  have h0 := euler_factor_pos (hs p hp)
  rw [← one_div]
  apply (le_div_iff₀ h0).mpr
  have hh : 0 ≤ (p:ℝ)⁻¹ := by positivity
  linarith

theorem tilt_ratio_le_of_logmoment (s : Finset ℕ)
    {δ M : ℝ} (hd : 0≤δ) (hd' : δ≤1/2)
    (hs : ∀ p∈s, Nat.Prime p) (hscale : ∀ p∈s, δ*Real.log p ≤ 1)
    (hM : δ*(∑ p∈s, Real.log p/p) ≤ M) :
    tiltedProduct s (-1+δ) / tiltedProduct s (-1) ≤
      Real.exp (Real.exp 1/(1-(2:ℝ)^(-(1/2:ℝ)))*M) := by
  let C := Real.exp 1/(1-(2:ℝ)^(-(1/2:ℝ)))
  have hC : 0 ≤ C := by
    apply div_nonneg (Real.exp_pos _).le
    exact sub_nonneg.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)).le
  have hU := product_pos_of_primes s hs
  apply (div_le_iff₀ hU).mpr
  have ht := tiltedProduct_le s hd hd' hs hscale
  rw [mul_assoc] at ht
  rw [mul_comm]
  exact ht.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hM hC)) hU.le)

#print axioms product_one_le
#print axioms tilt_ratio_le_of_logmoment
end BalancedPrimeMass
