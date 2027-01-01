import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Filter Topology
namespace AK
noncomputable section
def epsN (n : ℕ) := (Real.sqrt (Real.sqrt n))⁻¹
def intensity (u : ℝ) (n : ℕ) := 1 + u * epsN n
def sideD (d : ℕ) (u : ℝ) (n : ℕ) :=
  (intensity u n)^(1/(d:ℝ)) * (n:ℝ)^(1/(d:ℝ))

lemma int_pos {u : ℝ} (hu : u = 1 ∨ u = -1) {n : ℕ} (hn : 2 ≤ n) :
    0 < intensity u n := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hn)
  have he : 1 < Real.sqrt (Real.sqrt n) := by
    have H := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hn'
    rw [Real.sqrt_one] at H
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) H
  have hp : 0 < epsN n := inv_pos.mpr (by linarith)
  have hl : epsN n < 1 := inv_lt_one_of_one_lt₀ he
  unfold intensity
  rcases hu with rfl|rfl <;> linarith

lemma int_lim (u : ℝ) : Tendsto (intensity u) atTop (𝓝 1) := by
  have ht : Tendsto epsN atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  unfold intensity
  simpa [intensity,Function.comp_def] using (ht.const_mul u).const_add 1

lemma err_lim {u : ℝ} (hu : u = 1 ∨ u = -1) :
    Tendsto (fun n : ℕ => intensity u n * n / ((n:ℝ)-intensity u n*n)^2) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have H := (int_lim u).mul ht
  rw [mul_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hu2 : u^2=1 := by rcases hu with rfl|rfl <;> norm_num
  have he : ((n:ℝ)-intensity u n*n)^2 = (Real.sqrt n) * n := by
    rw [show (n:ℝ)-intensity u n*n = -(u * epsN n * n) by unfold intensity; ring,
        neg_sq,mul_pow,mul_pow,hu2,one_mul]
    unfold epsN
    rw [inv_pow,Real.sq_sqrt (Real.sqrt_nonneg _)]
    have hs := Real.sqrt_pos.mpr hn'
    field_simp
    <;> nlinarith [Real.sq_sqrt hn'.le]
  change intensity u n * (Real.sqrt n)⁻¹ = _
  rw [he]
  have hs := Real.sqrt_pos.mpr hn'
  field_simp

lemma scale_lim (u : ℝ) (d : ℕ) :
    Tendsto (fun n => (intensity u n)^(1/(d:ℝ))) atTop (𝓝 1) := by
  simpa using (int_lim u).rpow_const (Or.inl one_ne_zero : (1:ℝ) ≠ 0 ∨ 0 ≤ 1/(d:ℝ))

lemma side_lim (u : ℝ) {d : ℕ} (hd : 1 ≤ d) : Tendsto (sideD d u) atTop atTop := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from hd)
  have H := (tendsto_rpow_atTop (one_div_pos.mpr hd')).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  unfold sideD
  simpa only [sideD, Function.comp_def,mul_comm] using H.atTop_mul_pos zero_lt_one (scale_lim u d)

lemma side_pow {d : ℕ} (hd : 1 ≤ d) {u : ℝ} (hu : u = 1 ∨ u = -1)
    {n : ℕ} (hn : 2 ≤ n) : sideD d u n ^ d = intensity u n * n := by
  have hd' : d ≠ 0 := by omega
  rw [sideD,mul_pow,one_div,Real.rpow_inv_natCast_pow (int_pos hu hn).le hd',
    Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) hd']

lemma log_side {d : ℕ} (hd : 1 ≤ d) {u : ℝ} (hu : u = 1 ∨ u = -1) :
    Tendsto (fun n : ℕ => Real.log (sideD d u n ^ d) / Real.log n) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => (Real.log n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have H := (((int_lim u).log one_ne_zero).mul ht).add_const 1
  rw [mul_zero,zero_add] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hn)
  rw [side_pow hd hu hn,Real.log_mul (int_pos hu hn).ne' (by linarith : (n:ℝ) ≠ 0),
    add_div,div_self (Real.log_pos hn').ne',div_eq_mul_inv]
end
end AK
