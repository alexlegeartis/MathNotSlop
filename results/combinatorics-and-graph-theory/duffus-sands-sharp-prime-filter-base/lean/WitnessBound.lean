import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
open Real Filter Topology
namespace DS
lemma witness_bound {n t r : ℕ} {ε : ℝ} (hn : 1 < (n:ℝ)) (hr : r ≤ n)
    (ht : 2*n ≤ 2^t) (hs : 2*(t:ℝ) < (n:ℝ)^ε) (he : ε < 1)
    (hbig : 2 ≤ (n:ℝ)^(1-ε)) :
    let q := exp ((1-ε)*log n/n)
    (t:ℝ)*q^r + (n:ℝ)*q^((r:ℤ)-(2^t:ℕ)) < n := by
  intro q
  have np := zero_lt_one.trans hn
  have hq : 1 ≤ q := Real.one_le_exp_iff.mpr
    (div_nonneg (mul_nonneg (sub_nonneg.mpr he.le) (Real.log_nonneg hn.le)) np.le)
  have qn : q^n = (n:ℝ)^(1-ε) := by
    unfold q
    rw [← Real.exp_nat_mul,Real.rpow_def_of_pos np]
    congr 1
    field_simp <;> ring
  have a : (t:ℝ)*q^r < (n:ℝ)/2 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq hr) (Nat.cast_nonneg _)) ?_
    rw [qn]
    have hh := mul_lt_mul_of_pos_right hs (Real.rpow_pos_of_pos np (1-ε))
    rw [← Real.rpow_add np,show ε+(1-ε)=1 by ring,Real.rpow_one] at hh
    linarith
  have b : q^((r:ℤ)-(2^t:ℕ)) ≤ (1:ℝ)/2 := by
    have hh : (r:ℤ)-(2^t:ℕ) ≤ -(n:ℤ) := by omega
    refine (zpow_le_zpow_right₀ hq hh).trans ?_
    rw [zpow_neg,zpow_natCast,qn,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hbig
  linarith [mul_le_mul_of_nonneg_left b np.le]
lemma many_minimals {n t : ℕ} (hn : 2 ≤ (n:ℝ))
    (ht : 2*log n/log 2 ≤ (t:ℝ)) : 2*n ≤ 2^t := by
  have hp : 0 < (n:ℝ) := by linarith
  have h : (n:ℝ)^2 ≤ (2:ℝ)^t := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    norm_num
    exact (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp ht
  exact_mod_cast (show 2*(n:ℝ) ≤ (2:ℝ)^t by nlinarith)
end DS
namespace DS
lemma witness_eventual {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ n : ℕ in atTop,
                       let t := ⌈2*log n/log 2⌉₊
                       let r := n-t
                       let q := exp ((1-ε)*log n/n)
                       1 ≤ t ∧ 1 ≤ r ∧ (t:ℝ)*q^r + (n:ℝ)*q^((r:ℤ)-(2^t:ℕ)) < n := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have lp : 0 < log 2 := Real.log_pos (by norm_num)
  have ho := (isLittleO_log_rpow_atTop he).bound (show 0 < log 2/8 by positivity)
  filter_upwards [ht.eventually ho,ht.eventually (eventually_ge_atTop 2),
    ((tendsto_rpow_atTop he).comp ht).eventually (eventually_gt_atTop 4),
    ((tendsto_rpow_atTop (sub_pos.mpr he')).comp ht).eventually (eventually_ge_atTop 2)] with n h hn h4 h2
  let t := ⌈2*log n/log 2⌉₊
  change 2 ≤ (n:ℝ) at hn
  change 4 < (n:ℝ)^ε at h4
  have hn1 : 1 < (n:ℝ) := by linarith
  have ln := Real.log_pos hn1
  change ‖log (n:ℝ)‖ ≤ log 2/8 * ‖(n:ℝ)^ε‖ at h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ln,abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)] at h
  have hz : 0 < 2*log n/log 2 := by positivity
  have hceil : 2*log n/log 2 ≤ (t:ℝ) := Nat.le_ceil _
  have hsmall : 2*(t:ℝ) < (n:ℝ)^ε := by
    have huu : (t:ℝ) < 2*log n/log 2 + 1 := Nat.ceil_lt_add_one hz.le
    have hh : 2*log n/log 2 ≤ (n:ℝ)^ε/4 := (div_le_iff₀ lp).mpr (by linarith)
    linarith
  have htn : t < n := by
    have hi : (n:ℝ)^ε ≤ n := by simpa using Real.rpow_le_rpow_of_exponent_le hn1.le he'.le
    exact_mod_cast (show (t:ℝ) < n by linarith)
  have htp : 0 < t := by exact_mod_cast hz.trans_le hceil
  exact ⟨htp,Nat.sub_pos_of_lt htn,witness_bound hn1 (Nat.sub_le n t) (many_minimals hn hceil) hsmall he' h2⟩
end DS
