import Base
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Int.Interval
open Set
namespace SP
noncomputable section
private lemma band_ex (v : V) (hv : positive v) :
    ∃ k : ℤ, (v.1:ℝ) / v.2 ∈ Ico ((2:ℝ)^k) (2^(k+1)) :=
  exists_mem_Ico_zpow (div_pos (by exact_mod_cast hv.1) (by exact_mod_cast hv.2)) (by norm_num)
def dyad (v : V) : ℤ := if h : positive v then (band_ex v h).choose else 0
lemma dyad_bounds {v : V} (hv : positive v) :
    (2:ℝ)^dyad v * v.2 ≤ v.1 ∧ (v.1:ℝ) < (2:ℝ)^dyad v * 2 * v.2 := by
  have hb : (0:ℝ) < v.2 := by exact_mod_cast hv.2
  rw [dyad,dif_pos hv]
  obtain ⟨hl,hu⟩ := (band_ex v hv).choose_spec
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one] at hu
  exact ⟨(le_div_iff₀ hb).mp hl,(div_lt_iff₀ hb).mp hu⟩

lemma dyad_mem {v : V} (hv : positive v) (n : ℕ) (ha : v.1 ≤ n) (hb : v.2 ≤ n) :
    dyad v ∈ Finset.Icc (-((Nat.log 2 n + 1 : ℕ) : ℤ)) ((Nat.log 2 n + 1 : ℕ) : ℤ) := by
  let k := Nat.log 2 n + 1
  have H : (n : ℝ) < (2:ℝ)^(k:ℤ) := by
    rw [zpow_natCast]
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have h1 : (1:ℝ) ≤ v.1 := by exact_mod_cast hv.1
  have h2 : (1:ℝ) ≤ v.2 := by exact_mod_cast hv.2
  have h3 : (v.1:ℝ) < (2:ℝ)^(k:ℤ) := lt_of_le_of_lt (by exact_mod_cast ha) H
  have h4 : (v.2:ℝ) < (2:ℝ)^(k:ℤ) := lt_of_le_of_lt (by exact_mod_cast hb) H
  have hp : (0:ℝ) < 2^(dyad v) := by positivity
  obtain ⟨hl,hu⟩ := dyad_bounds hv
  rw [Finset.mem_Icc]
  constructor
  · have H' : (-(k:ℤ)) < dyad v + 1 := by
      rw [← zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2),
        zpow_neg,inv_lt_iff_one_lt_mul₀ (by positivity),zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one]
      nlinarith [mul_lt_mul_of_pos_left h4 (show 0 < (2:ℝ)^dyad v * 2 by positivity)]
    change -(k:ℤ) ≤ dyad v
    omega
  · change dyad v ≤ (k:ℤ)
    rw [← zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hp.le]

private lemma cross_dyad {v w : V} (hv : positive v) (hw : positive w) (h : dyad v = dyad w) :
    v.1*w.2 ≤ 2*(w.1*v.2) := by
  have hl := (dyad_bounds hw).1
  have hu := (dyad_bounds hv).2
  rw [h] at hu
  have H : (v.1:ℝ)*w.2 ≤ 2*((w.1:ℝ)*v.2) := by
    nlinarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) v.2),
      mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg (α:=ℝ) w.2)]
  exact_mod_cast H

lemma dyad_pair {v w : V} (hv : positive v) (hw : positive w) (h : dyad v = dyad w) :
    max (v.1*w.2) (w.1*v.2) ≤ 2*min (v.1*w.2) (w.1*v.2) := by
  have h₁ := cross_dyad hv hw h
  have h₂ := cross_dyad hw hv h.symm
  omega
end
end SP
