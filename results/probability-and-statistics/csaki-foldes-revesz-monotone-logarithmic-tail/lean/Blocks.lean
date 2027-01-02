import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Filter Topology
namespace Blocks
def n (j : ℕ) : ℕ := if j=0 then 0 else 2^(2^(j^2))
def m (j : ℕ) : ℕ := n j / j^4
lemma tower {j : ℕ} (h : 0<j) : n j = 2^(2^(j^2)) := if_neg h.ne'
lemma grows {j : ℕ} (h : 0<j) : 2^j ≤ n j := by
  rw [tower h]
  apply Nat.pow_le_pow_right (by decide : 0<2)
  have H : j^2 < 2^(j^2) := Nat.lt_pow_self (by decide)
  nlinarith
lemma jump {j : ℕ} (h : 0<j) : n j ^ 8 ≤ n (j+1) := by
  rw [tower h,tower (Nat.succ_pos j),←pow_mul]
  apply Nat.pow_le_pow_right (by decide : 0<2)
  rw [show 8=2^3 by norm_num,←pow_add]
  apply Nat.pow_le_pow_right (by decide : 0<2)
  nlinarith
lemma n_strict : StrictMono n := by
  apply strictMono_nat_of_lt_succ
  intro j
  by_cases h : j=0
  · subst j; norm_num [n]
  rw [tower (by omega : 0<j),tower (Nat.succ_pos j)]
  apply pow_lt_pow_right₀ (by decide : 1<(2:ℕ))
  apply pow_lt_pow_right₀ (by decide : 1<(2:ℕ))
  exact Nat.pow_lt_pow_left (Nat.lt_succ_self j) (by decide : 2≠0)
lemma log_ratio : Summable (fun j : ℕ => Real.log (n j)/Real.log (n (j+1))) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ)≤1/2) (by norm_num))
  · intro j
    by_cases h : j=0
    · subst j; simp [n]
    rw [tower (by omega : 0<j),tower (Nat.succ_pos j)]
    push_cast
    simp only [Real.log_pow]
    positivity
  intro j
  by_cases h : j=0
  · subst j; simp [n]
  rw [tower (by omega : 0<j),tower (Nat.succ_pos j)]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, one_div, inv_pow]
  rw [div_le_iff₀ (by positivity),← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  rw [mul_right_comm,←pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by nlinarith)) (by positivity)
lemma n_ratio : Summable (fun j : ℕ => (n j:ℝ)/n (j+1)) := by
  refine Summable.of_nonneg_of_le (fun j => by positivity) ?_ (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ)≤1/2) (by norm_num))
  intro j
  by_cases h : j=0
  · subst j; simp [n]
  have hj : 0<j := by omega
  have hp : 0<n j := lt_of_lt_of_le (by positivity) (grows hj)
  have hh := (Nat.pow_le_pow_right hp (by decide : 2≤8)).trans (jump hj)
  have H : n j * 2^j ≤ n (j+1) := (Nat.mul_le_mul_left _ (grows hj)).trans (by rwa [←sq])
  have h1 : 0<n (j+1) := hp.trans (n_strict (Nat.lt_succ_self _))
  rw [one_div,inv_pow,←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast H
lemma gap {j : ℕ} (hj : 0<j) : n j < m (j+1) := by
  have H : j+1 ≤ n j := (show j<2^j from Nat.lt_pow_self (by decide)).trans_le (grows hj)
  have h1 : 1<n j := by omega
  have h3 : (n j+1)*(j+1)^4 ≤ n (j+1) := by
    have he : 2*(n j)^5 ≤ n j ^ 8 := by
      rw [show 8=3+5 by decide,pow_add]
      exact Nat.mul_le_mul_right _ (by nlinarith [pow_lt_pow_right₀ h1 (by decide : 1 < 3)])
    nlinarith [Nat.mul_le_mul_right ((j+1)^4) (show n j+1 ≤ 2*n j by omega),
      Nat.mul_le_mul_left (2*n j) (Nat.pow_le_pow_left H 4),jump hj]
  exact (Nat.le_div_iff_mul_le (by positivity : 0<(j+1)^4)).mpr h3
lemma m_gap : ∀ᶠ j : ℕ in atTop, n j < m (j+1) := (eventually_gt_atTop 0).mono fun _ h => gap h
end Blocks
