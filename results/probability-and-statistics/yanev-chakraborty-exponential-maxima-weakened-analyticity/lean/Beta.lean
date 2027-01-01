import Core
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic
namespace MaximaThreshold
theorem betaNat (k r : ℕ) :
    (∫ x : ℝ in 0..1, x ^ k * (1-x) ^ r) =
    (k.factorial : ℝ) * r.factorial / (k+r+1).factorial := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have h := Complex.betaIntegral_eq_Gamma_mul_div ((k : ℂ)+1) ((r : ℂ)+1)
    (by simp; positivity) (by simp; positivity)
  rw [show (k : ℂ)+1+(r+1) = ((↑(k+r+1 : ℕ) : ℂ)+1) by push_cast; ring,
    Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial] at h
  simpa only [Complex.betaIntegral, add_sub_cancel_right, Complex.cpow_natCast,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow, Complex.ofReal_natCast] using h

theorem gap (d : ℕ) (hd : 1 < d) (k : ℕ) (hk : 2 ≤ k) :
    (d+k-1).factorial < d^k * k.factorial * (d-1).factorial := by
  have aux (i : ℕ) (hi : 1 ≤ i) :
      (d+i-1).factorial ≤ d^i * i.factorial * (d-1).factorial := by
    induction i, hi using Nat.le_induction with
    | base =>
      rw [show d+1-1=d by omega, pow_one, Nat.factorial_one, mul_one]
      exact le_of_eq (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ d)] using Nat.factorial_succ (d-1))
    | succ i hi ih =>
      rw [show d+(i+1)-1=d+i-1+1 by omega, Nat.factorial_succ, pow_succ, Nat.factorial_succ]
      calc
        _ ≤ (d*(i+1)) * (d^i * i.factorial * (d-1).factorial) :=
          Nat.mul_le_mul (by have := Nat.le_mul_of_pos_left i (by omega : 0 < d); rw [Nat.mul_add, Nat.mul_one]; omega) ih
        _ = _ := by ring
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [show d+i.succ-1=d+i-1+1 by omega, Nat.factorial_succ, pow_succ, Nat.factorial_succ]
  calc
    _ < (d*(i+1)) * (d+i-1).factorial := by
      apply Nat.mul_lt_mul_of_pos_right _ (Nat.factorial_pos _)
      have := Nat.mul_le_mul_right i hd
      rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ _ := by
      convert Nat.mul_le_mul_left (d*(i+1)) (aux i (by omega)) using 1 <;> ring
end MaximaThreshold
open MeasureTheory Set
noncomputable section
namespace Maxima
open MaximaThreshold
theorem mix_pow_left (d k : ℕ) (hd : 0 < d) :
    mix d (fun v => v^k) =
      (d:ℝ) * ((k.factorial:ℝ)*(d-1).factorial)/(d+k).factorial := by
  unfold mix
  simp only [w]
  have h : (fun v : ℝ => (d:ℝ)*(1-v)^(d-1)*v^k) =
    (fun v : ℝ => (d:ℝ)*(v^k*(1-v)^(d-1))) := by ext v; ring
  rw [h, avg_mul, avg_interval, betaNat]
  have hidx : k+(d-1)+1=d+k := by omega
  rw [hidx]
  ring

theorem mix_pow_right (d k : ℕ) (hd : 0 < d) :
    mix d (fun v => (1-v)^k) = (d:ℝ)/(d+k) := by
  unfold mix
  simp only [w]
  have h : (fun v : ℝ => (d:ℝ)*(1-v)^(d-1)*(1-v)^k) =
    (fun v : ℝ => (d:ℝ)*(v^0*(1-v)^(d-1+k))) := by
    ext v; rw [pow_zero, one_mul, pow_add]; ring
  rw [h, avg_mul, avg_interval, betaNat]
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Nat.zero_add]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hidx : ((d-1+k:ℕ):ℝ)+1 = (d:ℝ)+k := by
    exact_mod_cast (show d-1+k+1=d+k by omega)
  rw [hidx]
  have hp : (0:ℝ) < ((d-1+k).factorial:ℝ) := by positivity
  have hp' : (0:ℝ)<(d:ℝ)+k := by positivity
  field_simp

theorem mix_const (d : ℕ) (hd : 0 < d) (a : ℝ) :
    mix d (fun _ => a) = a := by
  have h := mix_pow_right d 0 hd
  have hn : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [pow_zero, Nat.cast_zero, add_zero, div_self hn] at h
  calc
    _ = a * mix d (fun _ => 1) := by rw [← mix_mul]; simp
    _ = a := by rw [h, mul_one]

theorem avg_pow (k : ℕ) :
    avg (fun v => v^k) = 1/((k:ℝ)+1) := by
  rw [avg_interval]
  have h := betaNat k 0
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, Nat.add_zero] at h
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at h
  have hp : (0:ℝ)<(k.factorial:ℝ) := by positivity
  rw [h]
  field_simp

theorem moment_step_strict (d k : ℕ) (hd : 1 < d) (hk : 2 ≤ k) :
    (d:ℝ)^k * mix d (fun v => v^k) > (d:ℝ)/((d:ℝ)+k) := by
  rw [mix_pow_left d k (by omega)]
  have he : (d+k).factorial = (d+k) * (d+k-1).factorial := by
    conv_lhs => rw [show d+k=d+k-1+1 by omega, Nat.factorial_succ]
    congr 1; omega
  rw [he, Nat.cast_mul, Nat.cast_add]
  have hg := gap d hd k hk
  have hgr : ((d+k-1).factorial:ℝ) < (d:ℝ)^k * k.factorial * (d-1).factorial := by exact_mod_cast hg
  have hp : (0:ℝ)<(d:ℝ) := by positivity
  have hp2 : (0:ℝ)<(d:ℝ)+k := by positivity
  have hp3 : (0:ℝ)<((d+k-1).factorial:ℝ) := by positivity
  field_simp
  nlinarith [mul_lt_mul_of_pos_left hgr hp]
end Maxima
