import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
open Real Set
namespace Departure
theorem downgrade {m : ℝ → ℝ} {a b C M : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 ≤ C) (hm : ∀ s, m s ∈ Icc 1 (1+M))
    (h : ∀ s t, |m s-m t| ≤ C*|s-t|^b) (s t : ℝ) :
    |m s-m t| ≤ max C M * |s-t|^a := by
  rcases le_total |s-t| 1 with hst|hst
  · exact (h s t).trans (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hst ha.le hab)
      (Real.rpow_nonneg (abs_nonneg _) _) (hc.trans (le_max_left _ _)))
  · have hh : |m s-m t| ≤ M := abs_le.mpr
      ⟨by linarith [(hm s).1,(hm t).2],by linarith [(hm s).2,(hm t).1]⟩
    exact (hh.trans (le_max_right C M)).trans (le_mul_of_one_le_right
      (hc.trans (le_max_left _ _)) (Real.one_le_rpow hst ha.le))

theorem modulus_subadd {a x y : ℝ} (ha : 0 < a) (hu : a ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)^a ≤ x^a+y^a := Real.rpow_add_le_add_rpow hx hy ha.le hu

theorem modulus_scale {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) {s : ℝ} (hs : 0 < s) :
    s*(1/s)^a ≤ 1+s := by
  rcases le_total (1/s) 1 with h|h
  · have hh := Real.rpow_le_one (one_div_pos.mpr hs).le h ha.le
    exact (mul_le_of_le_one_right hs.le hh).trans (le_add_of_nonneg_left zero_le_one)
  · have hh := Real.rpow_le_rpow_of_exponent_le h hu
    rw [Real.rpow_one] at hh
    refine (mul_le_mul_of_nonneg_left hh hs.le).trans ?_
    rw [mul_div_cancel₀ _ hs.ne']
    exact le_add_of_nonneg_right hs.le
end Departure
