import ChartBody
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Ring.Pow

namespace KoldobskySplit
lemma width_threshold {d : ℕ} (hd : 0 < d) {w : ℝ} (hw : 0 ≤ w)
    (h : 64 * (d : ℝ)^5 ≤ w^2) :
    8 * (d : ℝ)^2 * Real.sqrt d ≤ w := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) hw
  have hD : 0 ≤ (d : ℝ) := by positivity
  calc
    (8 * (d : ℝ)^2 * Real.sqrt d)^2 = 64 * (d : ℝ)^5 := by
      rw [mul_pow, Real.sq_sqrt hD]
      ring
    _ ≤ _ := h

lemma one_plus_pow_upper (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (1+r)^d * (1-(d:ℝ)*r) ≤ 1 := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    have h : (1+r)*(1-((k : ℝ)+1)*r) ≤ 1-(k:ℝ)*r := by
      have hh := mul_nonneg (show 0 ≤ (k : ℝ)+1 by positivity) (sq_nonneg r)
      nlinarith
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans ih

lemma coeff_upper {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (hd : (d:ℝ)*r ≤ 1/8) :
    (1+r)^d ≤ (8/7 : ℝ) := by
  have h := one_plus_pow_upper d hr
  have hh : (1+r)^d * (7/8 : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (show (7/8 : ℝ) ≤ 1-(d:ℝ)*r by linarith) (by positivity)).trans h
  linarith

lemma coeff_lower {d : ℕ} {r : ℝ} (hr : r ≤ 1) (hd : (d:ℝ)*r ≤ 1/4) :
    (3/4 : ℝ) ≤ (1-r)^d := by
  have hh := one_add_mul_le_pow (a := -r) (by linarith : (-2:ℝ) ≤ -r) d
  rw [← sub_eq_add_neg] at hh
  linarith

lemma unit_scaled_mass {d : ℕ} (hd : 0 < d) {M : ℝ} (hM : 0 ≤ M)
    (hMass : (2 : ℝ)^d ≤ (d.factorial : ℝ)*M^d) :
    2 ≤ d*M := by
  apply le_of_pow_le_pow_left₀ hd.ne' (by positivity)
  have hf : (d.factorial : ℝ) ≤ (d:ℝ)^d := by exact_mod_cast Nat.factorial_le_pow d
  calc
    (2:ℝ)^d ≤ (d.factorial : ℝ)*M^d := hMass
    _ ≤ (d:ℝ)^d * M^d := mul_le_mul_of_nonneg_right hf (by positivity)
    _ = _ := (mul_pow _ _ _).symm

#print axioms coeff_upper
#print axioms coeff_lower
end KoldobskySplit
