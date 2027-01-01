import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
namespace Katona
open scoped ENNReal
lemma scalar_sq {s p a b t u : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞)
    (ha : a ≤ t/p) (hb : b ≤ t/p) (hu : u ≤ s) (ht : s*t ≤ p) :
    s^2*a*b + 2*u*(a*b)^((1/2):ℝ) ≤ (3*s/p)*t := by
  have H : s*(t/p) ≤ 1 := by
    rw [div_eq_mul_inv,← mul_assoc,← div_eq_mul_inv]
    exact (ENNReal.div_le_iff hp hp').mpr (by simpa using ht)
  have R : (a*b)^((1/2):ℝ) ≤ t/p := by
    have h := ENNReal.rpow_le_rpow (mul_le_mul' ha hb) (show (0:ℝ) ≤ 1/2 by norm_num)
    rw [← pow_two,one_div] at h
    rw [one_div]
    apply h.trans; exact le_of_eq (by simpa using
      (ENNReal.pow_rpow_inv_natCast (n:=2) (by decide) (t/p)))
  calc
    _ ≤ s^2*(t/p)*(t/p) + 2*s*(t/p) :=
      by gcongr
    _ = (s*(t/p))*(s*(t/p)) + 2*s*(t/p) := by ring
    _ ≤ 1*(s*(t/p)) + 2*s*(t/p) := by gcongr
    _ = _ := by simp only [div_eq_mul_inv]; ring
lemma scalar_ratio {p s : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞)
    (hk : 3*s/p ≠ 0) (hk' : 3*s/p ≠ ∞) :
    p*s/6 ≤ (s^2/2)/(3*s/p) := by
  apply (ENNReal.le_div_iff_mul_le (Or.inl hk) (Or.inl hk')).mpr
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by simp))).mpr
  calc
    _ = (p*p⁻¹)*(6*(6:ℝ≥0∞)⁻¹)*s^2 := by simp only [div_eq_mul_inv]; ring
    _ = s^2 := by rw [ENNReal.mul_inv_cancel hp hp', ENNReal.mul_inv_cancel (by norm_num : (6:ℝ≥0∞) ≠ 0) (by simp),one_mul,one_mul]
    _ ≤ _ := le_rfl
end Katona
