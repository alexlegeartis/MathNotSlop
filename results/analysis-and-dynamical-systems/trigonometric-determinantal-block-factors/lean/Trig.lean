module
public import Fourier

@[expose] public section
open scoped Matrix ComplexConjugate BigOperators
open Matrix Polynomial Finset
namespace TDBF
noncomputable def trig (k : ℕ) : LC :=
  ∑ a∈range (2+k+1),∑ b∈range (2+k+1),
     AddMonoidAlgebra.single ((a:ℤ)-(b:ℤ))
      (((4:ℂ)^(2+k))⁻¹ * (p k).coeff a * conj ((p k).coeff b))

theorem trig_coeff (k : ℕ) (d : ℤ) :
    (trig k).coeff d=((4:ℂ)^(2+k))⁻¹ * corr (p k) (2+k) d := by
  unfold trig corr
  simp only [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single,Finsupp.single_apply,mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  split_ifs <;> ring

theorem conj_inv_of_unit_circle {z : ℂ} (hz : ‖z‖=1) : conj z=z⁻¹ := by
  have hn : z≠0 := by intro h; simp [h] at hz
  have h : conj z*z=1 := by rw [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hz]; norm_num
  rw [←one_div]
  exact (eq_div_iff hn).mpr h

/-- Exact evaluation as the trigonometric polynomial with the prescribed
real [0,1] symbol; no numerical Fourier calculation. -/
theorem trig_eval (k : ℕ) {z : ℂ} (hz : ‖z‖=1)
    (hn : z≠0 := by intro h; simp [h] at hz) :
    evalL z hn (trig k)=(symbol k z:ℂ) := by
  unfold trig symbol
  push_cast
  have hnorm : ((‖(p k).eval z‖:ℝ):ℂ)^2 = (p k).eval z*conj ((p k).eval z) := by
    rw [←Complex.ofReal_pow,←Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,mul_comm]
  rw [hnorm]
  have hdegree : (p k).natDegree<2+k+1 := by rw [p_deg]; omega
  rw [Polynomial.eval_eq_sum_range' hdegree, map_sum]
  simp only [map_sum,evalL_single]
  simp only [map_sum,map_mul,map_pow,mul_sum,sum_mul]
  -- choose first sum as coefficient of z^a and second as conjugated coefficient
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [conj_inv_of_unit_circle hz,zpow_sub₀ hn,zpow_natCast,zpow_natCast,div_eq_mul_inv,inv_pow]
  ring

theorem trig_top_ne_zero (k : ℕ) : (trig k).coeff (2+k:ℕ)≠0 := by
  rw [trig_coeff]
  apply mul_ne_zero (inv_ne_zero (pow_ne_zero _ (by norm_num)))
  unfold corr
  rw [Finset.sum_eq_single (2+k)]
  · rw [Finset.sum_eq_single 0]
    · rw [if_pos (by push_cast; ring),p_lc,p_constant]
      split_ifs <;> simp
    · intro b hb hne
      rw [if_neg]
      intro h; apply hne; omega
    · simp
  · intro a ha hne
    apply Finset.sum_eq_zero
    intro b hb
    rw [if_neg]
    intro h
    have ha' := mem_range.mp ha
    omega
  · simp

theorem trig_band (k : ℕ) (d : ℤ) (hd : ((2+k:ℕ):ℤ)<d ∨ d < -((2+k:ℕ):ℤ)) :
    (trig k).coeff d=0 := by rw [trig_coeff,corr_band _ _ _ hd,mul_zero]

#print axioms TDBF.trig_eval
#print axioms TDBF.trig_top_ne_zero
end TDBF
