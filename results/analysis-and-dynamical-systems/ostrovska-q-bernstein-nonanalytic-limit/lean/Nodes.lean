import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Filter Set
open scoped Topology
noncomputable section
namespace QB

def node (q : ℝ) (n k : ℕ) : ℝ := (q^k - 1)/(q^n - 1)
def invPow (q : ℝ) (d : ℕ) : ℝ := (q⁻¹)^d

theorem hp (q : ℝ) (hq : 1 < q) (n : ℕ) (hn : 0 < n) : 0 < q^n-1 := by
  have := pow_lt_pow_right₀ hq hn
  simpa using sub_pos.mpr this

theorem node_nonneg {q : ℝ} (hq : 1 < q) (n k : ℕ) : 0 ≤ node q n k := by
  apply div_nonneg
  · have := pow_le_pow_right₀ (le_of_lt hq) (Nat.zero_le k)
    simpa using sub_nonneg.mpr this
  · have := pow_le_pow_right₀ (le_of_lt hq) (Nat.zero_le n)
    simpa using sub_nonneg.mpr this

theorem node_le_one {q : ℝ} (hq : 1 < q) {n k : ℕ} (h : k ≤ n) : node q n k ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [node]
  · apply (div_le_iff₀ (hp q hq n hn)).2
    simp only [one_mul]
    exact sub_le_sub_right (pow_le_pow_right₀ (le_of_lt hq) h) _

theorem node_pos {q : ℝ} (hq : 1 < q) {n k : ℕ} (hn : 0<n) (hk : 0<k) : 0 < node q n k :=
  div_pos (hp q hq k hk) (hp q hq n hn)

theorem node_lt_one {q : ℝ} (hq : 1 < q) {n k : ℕ} (h : k < n) : node q n k < 1 := by
  apply (div_lt_iff₀ (hp q hq n (by omega))).2
  simp only [one_mul]
  exact sub_lt_sub_right (pow_lt_pow_right₀ hq h) _

theorem node_zero (q : ℝ) (n : ℕ) : node q n 0 = 0 := by simp [node]
theorem node_diag {q : ℝ} (hq : 1<q) {n : ℕ} (hn : 0<n) : node q n n = 1 := by
  exact div_self (ne_of_gt (hp q hq n hn))

theorem node_eq_scaled {q : ℝ} (hq : 1<q) {k d : ℕ} (h : 0 < k+d) :
    node q (k+d) k = invPow q d * (1-invPow q k)/(1-invPow q (k+d)) := by
  have hq0 : q ≠ 0 := by linarith
  have hpk : q^k ≠ 0 := pow_ne_zero _ hq0
  have hpd : q^d ≠ 0 := pow_ne_zero _ hq0
  have hpn : q^(k+d)-1 ≠ 0 := ne_of_gt (hp q hq _ h)
  unfold node invPow
  simp only [inv_pow, pow_add] at *
  have hden : 1 - (q^k*q^d)⁻¹ ≠ 0 := by
    intro H
    apply hpn
    field_simp [hpk,hpd] at H
    linarith
  field_simp [hpk,hpd,hpn,hden]

theorem invPow_pos {q : ℝ} (hq : 1<q) (n : ℕ) : 0 < invPow q n := by
  unfold invPow; positivity

theorem invPow_lt_one {q : ℝ} (hq : 1<q) {n : ℕ} (hn : 0<n) : invPow q n < 1 := by
  unfold invPow
  have h : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  exact pow_lt_one₀ (by positivity) h (by omega)

theorem invPow_le_one {q : ℝ} (hq : 1<q) (n : ℕ) : invPow q n ≤ 1 := by
  rcases n with _|n
  · simp [invPow]
  · exact (invPow_lt_one hq (by omega)).le

theorem invPow_tendsto {q : ℝ} (hq : 1<q) : Tendsto (invPow q) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq)

theorem invPow_strictAnti {q : ℝ} (hq : 1<q) : StrictAnti (invPow q) := by
  unfold invPow
  exact pow_right_strictAnti₀ (by positivity) (inv_lt_one_of_one_lt₀ hq)

theorem node_bounds {q : ℝ} (hq : 1<q) {k d : ℕ} (hk : 0<k) (hd : 0<d) :
    invPow q d * (1-invPow q k) < node q (k+d) k ∧ node q (k+d) k < invPow q d := by
  rw [node_eq_scaled hq (by omega)]
  have hp := invPow_pos hq d
  have h1 := invPow_lt_one hq hk
  have h2 := invPow_pos hq (k+d)
  have h3 := invPow_lt_one hq (show 0<k+d by omega)
  have h4 := invPow_strictAnti hq (show k<k+d by omega)
  constructor
  · apply (lt_div_iff₀ (by linarith : 0<1-invPow q (k+d))).2
    nlinarith [mul_pos (mul_pos hp (sub_pos.mpr h1)) h2]
  · apply (div_lt_iff₀ (by linarith : 0<1-invPow q (k+d))).2
    nlinarith [mul_pos hp (sub_pos.mpr h4)]

theorem node_fixed_k_anti {q : ℝ} (hq : 1<q) {k n m : ℕ} (hk : 0<k) (hn : 0<n) (h : n<m) :
    node q m k < node q n k := by
  unfold node
  apply div_lt_div_of_pos_left (hp q hq k hk) (hp q hq n hn)
  exact sub_lt_sub_right (pow_lt_pow_right₀ hq h) _

theorem node_fixed_d_mono {q : ℝ} (hq : 1<q) {d k l : ℕ} (hd : 0<d) (h : k<l) :
    node q (k+d) k < node q (l+d) l := by
  unfold node
  rw [pow_add,pow_add]
  apply (div_lt_div_iff₀ (by rw [←pow_add]; exact hp q hq _ (by omega)) (by rw [←pow_add]; exact hp q hq _ (by omega))).2
  have h1 := pow_lt_pow_right₀ hq h
  have h2 := hp q hq d hd
  nlinarith [mul_pos (sub_pos.mpr h1) h2]

end QB
