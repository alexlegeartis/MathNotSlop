import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
namespace AreaScale
lemma scalar_sep {p : ℕ} (hp : 7 ≤ p) (ho : Odd p) (S : ℤ)
    (h : ∃ d : ℤ, (d = 1 ∨ d = -1 ∨ d = 3 ∨ d = -3) ∧
      (S : ZMod p) = ((d * (((p:ℤ)-1)/2) : ℤ) : ZMod p)) (n : ℤ) :
    ((p:ℝ)-3)/(2*p) ≤ |(S:ℝ)/p-n| := by
  obtain ⟨d, hd, eq⟩ := h
  obtain ⟨a, ha⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp eq
  have hodd : (p:ℤ) = 2*(((p:ℤ)-1)/2)+1 := by
    obtain ⟨k,hk⟩ := ho
    omega
  have hid : 2*(S-(p:ℤ)*n) = (p:ℤ)*(d-2*a-2*n)-d := by
    rw [show S = d * (((p:ℤ)-1)/2) - p*a by linarith]
    linear_combination -d * hodd
  have hd' : -3 ≤ d ∧ d ≤ 3 := by omega
  have hl : (p:ℤ)-3 ≤ |2*(S-(p:ℤ)*n)| := by
    rw [hid]
    rcases (show d-2*a-2*n ≤ -1 ∨ 1 ≤ d-2*a-2*n by omega) with h1|h1
    · have ht := mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg p)
      have hn := neg_le_abs ((p:ℤ)*(d-2*a-2*n)-d)
      linarith
    · have ht := mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg p)
      have hn := le_abs_self ((p:ℤ)*(d-2*a-2*n)-d)
      linarith
  have hr : (p:ℝ)-3 ≤ |2*((S:ℝ)-p*n)| := by exact_mod_cast hl
  have pos : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  rw [show (S:ℝ)/p-n = 2*((S:ℝ)-p*n)/(2*p) by field_simp <;> ring,
    abs_div, abs_of_pos (show (0:ℝ) < 2*p by positivity)]
  exact div_le_div_of_nonneg_right hr (by positivity)
end AreaScale
