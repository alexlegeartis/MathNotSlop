import GaussianPoly

namespace ST
open Set Filter MeasureTheory Polynomial
open scoped ENNReal Topology Polynomial
noncomputable section

theorem coeff_gd (p : ℝ[X]) (n : ℕ) :
    (gd p).coeff n = p.coeff (n+1)*(n+1) - 2*(if n=0 then 0 else p.coeff (n-1)) := by
  cases n with
  | zero => simp [gd,mul_assoc,coeff_derivative,coeff_C_mul]
  | succ n => simp [gd,mul_assoc,coeff_derivative,coeff_C_mul,coeff_X_mul,Nat.cast_succ]

theorem hd_at_zero (k : ℕ) : hd k 0=(gp hpoly k).coeff 0 := by
  unfold hd Pg
  rw [coeff_zero_eq_eval_zero]
  norm_num

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem hd_boundary :
    hd 0 0=0 ∧ hd 1 0=0 ∧ hd 3 0= -12 ∧ hd 5 0=360 ∧ hd 7 0= -10080 ∧
    hd 9 0=302400 ∧ hd 11 0= -9979200 ∧ hd 13 0=363242880 ∧ hd 15 0= -14529715200 := by
  simp only [hd_at_zero]
  norm_num [gp,coeff_gd,hpoly,coeff_X_pow,coeff_C_mul,coeff_sub]

theorem Hp1 : Hp 1=Polynomial.C 2*X := by
  norm_num [Hp,gp,gd,derivative_mul,derivative_X,derivative_C,Polynomial.C_ofNat]

theorem Hp3 : Hp 3=Polynomial.C 8*X^3-Polynomial.C 12*X := by
  norm_num [Hp,gp,gd,derivative_sub,derivative_mul,derivative_X,derivative_C,derivative_pow,Polynomial.C_ofNat] <;> ring

theorem Hp5 : Hp 5=Polynomial.C 32*X^5-Polynomial.C 160*X^3+Polynomial.C 120*X := by
  norm_num [Hp,gp,gd,derivative_sub,derivative_mul,derivative_X,derivative_C,derivative_pow,Polynomial.C_ofNat] <;> ring

theorem hpoly_split :
    hpoly = Polynomial.C (1/32:ℝ)*Hp 5+
      Polynomial.C (3/8:ℝ)*Hp 3+Polynomial.C (3/8:ℝ)*Hp 1 := by
  rw [Hp1,Hp3,Hp5]
  unfold hpoly
  ext n
  simp only [mul_add,mul_sub,mul_assoc,← Polynomial.C_mul,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
  by_cases h5 : n=5 <;> by_cases h3 : n=3 <;> by_cases h1 : 1=n <;> simp_all <;> norm_num

theorem gp_Hp16 (k : ℕ) : gp (Hp k) 16=Hp (k+16) := by
  unfold Hp
  rw [gp_C_mul,gp_gp,pow_add]
  norm_num

theorem hd16_split (x : ℝ) :
    hd 16 x=(H 21 x/32+3*H 19 x/8+3*H 17 x/8)*Real.exp (-(x^2)) := by
  unfold hd
  rw [hpoly_split,gp_add,gp_add,gp_C_mul,gp_C_mul,gp_C_mul,gp_Hp16,gp_Hp16,gp_Hp16]
  unfold Pg H
  simp only [eval_add,eval_mul,eval_C]
  norm_num
  ring

end
end ST
