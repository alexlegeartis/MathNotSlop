import Actual
import Poly
namespace GuoQi
open Set
lemma actualG_compare (dg : DigammaInput) (i : ℕ) (hi : 1 ≤ i)
    (h : StrictAntiOn (G (i+1)) (Ioi 0)) {x y : ℝ} (hx : -1 < x) (hxy : x < y) :
    (Odd i → actualG i y < actualG i x) ∧ (Even i → actualG i x < actualG i y) := by
  have hx' : 0 < x+1 := by linarith
  have hy' : 0 < y+1 := by linarith
  have hlt : Real.sqrt (x+1) < Real.sqrt (y+1) :=
    Real.sqrt_lt_sqrt hx'.le (by linarith)
  have hg := h (Real.sqrt_pos.mpr hx') (Real.sqrt_pos.mpr hy') hlt
  rw [actualG_eq dg i hi hx,actualG_eq dg i hi (hx.trans hxy)]
  constructor
  · intro ho
    rw [coeff_odd ho]
    exact mul_lt_mul_of_pos_left hg (by positivity)
  · intro he
    rw [coeff_even he]
    exact mul_lt_mul_of_neg_left hg (by simp <;> positivity)
end GuoQi
