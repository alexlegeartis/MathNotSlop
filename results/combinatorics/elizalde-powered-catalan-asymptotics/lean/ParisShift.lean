import Touchard
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
open Filter Topology Real TouchPeak
namespace PoweredCatalan
noncomputable section
lemma peak_form (n : ℕ) : peakExp n = exp (h n) * (h n / exp 1)^n := by
  have E : phi n (h n) = h n + (n:ℝ)*(log (h n)-1) := by
    unfold phi
    linarith [eqn n]
  rw [peakExp,E,Real.exp_add,Real.exp_nat_mul,Real.exp_sub,Real.exp_log (TouchPeak.pos n)]

def ParisRaw : Prop := Tendsto (fun n : ℕ =>
    sm n * √(2*π*((n:ℝ)+1)*log (h (n+1))) * (log (h (n+1))-1)^n /
      (fac n*exp (h (n+1)))) atTop (𝓝 1)

lemma paris_shift (R : ParisRaw) (S : StirlingInput) : ParisInput := by
  unfold ParisRaw at R
  unfold StirlingInput at S
  unfold ParisInput
  have A : Tendsto (fun n : ℕ => 1+1/(n:ℝ)) atTop (𝓝 1) := by
    simpa [Function.comp_def,one_div] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_add 1
  have B := (A.mul adjacent_log).sqrt
  have E := (Real.tendsto_one_add_div_pow_exp 1).div_const (exp 1)
  have H := (((R.mul S).div B (by simp)).div E (by simp [Real.exp_ne_zero])).mul
    (adjacent_peak.div adjacent_h one_ne_zero)
  simp only [one_mul,Real.sqrt_one,div_one,div_self (Real.exp_ne_zero 1)] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp := TouchPeak.pos n
  have hq := TouchPeak.pos (n+1)
  have lp := log_peak_pos n
  have lq := log_peak_pos (n+1)
  have fp := fac_pos n
  have pp := peak_exp_pos n
  have wp : log (h (n+1))-1 = ((n:ℝ)+1)/h (n+1) := by
    rw [eq_div_iff hq.ne',mul_comm,eqn,Nat.cast_succ]
  have sp : 0 < 2*π*(n:ℝ) := by positivity
  have V : √(2*π*((n:ℝ)+1)*log (h (n+1))) =
      √(2*π*(n:ℝ))*√(log (h n))*√((1+1/(n:ℝ))*(log (h (n+1))/log (h n))) := by
    rw [← Real.sqrt_mul sp.le,← Real.sqrt_mul (mul_nonneg sp.le lp.le)]
    congr 1
    field_simp
    <;> ring
  change (sm n * √(2*π*((n:ℝ)+1)*log (h (n+1))) * (log (h (n+1))-1)^n /
      (fac n*exp (h (n+1))) * (fac n/(√(2*π*(n:ℝ))*((n:ℝ)/exp 1)^n)) /
      √((1+1/(n:ℝ))*(log (h (n+1))/log (h n))) /
      ((1+1/(n:ℝ))^n/exp 1)) *
      ((peakExp (n+1)/peakExp n/h n)/(h (n+1)/h n))=_
  rw [V,wp,peak_form (n+1),pow_succ (h (n+1)/exp 1)]
  rw [show (1+1/(n:ℝ))^n = (((n:ℝ)+1)/n)^n by congr 1; field_simp]
  simp only [div_pow]
  field_simp
  <;> ring
end
end PoweredCatalan
