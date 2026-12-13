import BarrierStirling
open scoped BigOperators
namespace OSP.Erdos413

theorem log_four_ge_one : 1 ≤ Real.log (4:ℝ) := by
  have H := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
  rw [Real.log_inv] at H
  norm_num at H
  rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  linarith

theorem factorial_overflow_exp {lam : ℝ} (hlam : 0≤lam) {r : ℕ} (hr : 0<r)
    (hs : 16*lam ≤ (r:ℝ)) :
    lam^r/(r.factorial:ℝ) ≤ Real.exp (-(r:ℝ)) := by
  by_cases hz : lam=0
  · simp [hz,Nat.ne_of_gt hr,(Real.exp_pos _).le]
  have hl : 0<lam := lt_of_le_of_ne hlam (Ne.symm hz)
  have hR : (0:ℝ)<r := Nat.cast_pos.mpr hr
  have hF : (0:ℝ)<r.factorial := Nat.cast_pos.mpr (Nat.factorial_pos r)
  apply (Real.log_le_log_iff (div_pos (pow_pos hl _) hF) (Real.exp_pos _)).1
  rw [Real.log_div (pow_ne_zero _ hl.ne') hF.ne',Real.log_pow,Real.log_exp]
  have h1 := (logFactorialError_bounds hr).1
  unfold logFactorialError at h1
  have ha : lam≤(r:ℝ)/16 := (le_div_iff₀ (by norm_num : (0:ℝ)<16)).mpr (by linarith only [hs])
  have hb := Real.log_le_log hl ha
  rw [Real.log_div hR.ne' (by norm_num : (16:ℝ)≠0)] at hb
  have hc : (2:ℝ)≤Real.log 16 := by
    rw [show (16:ℝ)=4*4 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_four_ge_one]
  have hd := mul_le_mul_of_nonneg_left (show Real.log lam≤Real.log (r:ℝ)-2 by linarith) hR.le
  nlinarith only [h1,hd]

#print axioms factorial_overflow_exp
end OSP.Erdos413
