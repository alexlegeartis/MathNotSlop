import Mathlib.Data.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace BKV
theorem directional_bounds {Q Q0 q R v w L1 L2 L3 : ℝ} (x : ℝ)
    (h0 : 0 < Q0) (hQ : Q0 ≤ Q) (hq : |q| ≤ R)
    (hv : |v| ≤ 1) (hw : |w| ≤ 1)
    (h1 : |L1| ≤ 1) (h2 : |L2| ≤ 2) (h3 : |L3| ≤ 6) :
    |q/Q-v*x+L1*w*x^2| ≤ (R/Q0+2)*(1+x^6) ∧
    |2*v^2/Q-q^2/Q^2+L2*w^2*x^4| ≤ (2/Q0+R^2/Q0^2+2)*(1+x^6) ∧
    |-6*v^2*q/Q^2+2*q^3/Q^3+L3*w^3*x^6| ≤ (6*R/Q0^2+2*R^3/Q0^3+6)*(1+x^6) := by
  have hp := h0.trans_le hQ
  have hr := (abs_nonneg q).trans hq
  have hx (n : ℕ) (hn : n ≤ 6) : |x|^n ≤ 1+x^6 := by
    rcases le_total |x| 1 with h|h
    · exact (pow_le_one₀ (abs_nonneg x) h).trans (le_add_of_nonneg_right (by positivity))
    · have h6 := pow_le_pow_right₀ h hn
      rw [show |x|^6 = x^6 by rw [← abs_pow, abs_of_nonneg (by positivity)]] at h6
      exact h6.trans (le_add_of_nonneg_left zero_le_one)
  have hx1 := hx 1 (by decide)
  rw [pow_one] at hx1
  have hx2 := hx 2 (by decide)
  have hx4 := hx 4 (by decide)
  have hx6 := hx 6 (by decide)
  have lift (z : ℝ) (hz : 0 ≤ z) : z ≤ z*(1+x^6) :=
    le_mul_of_one_le_right hz (le_add_of_nonneg_right (by positivity))
  refine ⟨?_,?_,?_⟩
  · rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    simp only [abs_neg, abs_div, abs_of_pos hp, abs_mul, abs_pow]
    calc
      _ ≤ R/Q0 + 1*(1+x^6) + 1*1*(1+x^6) := by gcongr
      _ ≤ _ := by linarith only [lift (R/Q0) (by positivity)]
  · rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    simp only [abs_neg, abs_div, abs_mul, abs_pow, abs_of_pos hp, abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ 2*1^2/Q0 + R^2/Q0^2 + 2*1^2*(1+x^6) := by gcongr
      _ ≤ _ := by linarith only [lift (2/Q0+R^2/Q0^2) (by positivity)]
  · refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    simp only [abs_neg, abs_div, abs_mul, abs_pow, abs_of_pos hp, abs_neg,
      abs_of_pos (by norm_num : (0:ℝ)<2), abs_of_pos (by norm_num : (0:ℝ)<6)]
    calc
      _ ≤ 6*1^2*R/Q0^2 + 2*R^3/Q0^3 + 6*1^3*(1+x^6) := by gcongr
      _ ≤ _ := by linarith only [lift (6*R/Q0^2+2*R^3/Q0^3) (by positivity)]
end BKV
