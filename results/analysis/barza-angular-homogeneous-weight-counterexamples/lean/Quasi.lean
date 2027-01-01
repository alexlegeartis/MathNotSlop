import Base
open Set
namespace Barza
noncomputable section
lemma radial_quasi {ρ : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hp : ∀ t : ℝ, 0 < t → 0 ≤ ρ t)
    (ha : AntitoneOn ρ (Ioi 0))
    (hm : MonotoneOn (fun t => t * ρ t) (Ioi 0)) :
    MonotoneOn (fun z : ℝ => (ρ (z^(-1/b)))^b) (Ioi 0) ∧
    AntitoneOn (fun z : ℝ => (ρ (z^(-1/b)))^b / z) (Ioi 0) := by
  have hn : (-1:ℝ)/b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hb.le
  have eq (z : ℝ) (hz : 0 < z) :
      (ρ (z^(-1/b)))^b / z = (z^(-1/b) * ρ (z^(-1/b)))^b := by
    rw [Real.mul_rpow (Real.rpow_nonneg hz.le _) (hp _ (Real.rpow_pos_of_pos hz _)),
      ← Real.rpow_mul hz.le, div_mul_cancel₀ _ hb.ne', Real.rpow_neg hz.le,
      Real.rpow_one, div_eq_mul_inv, mul_comm]
  constructor
  · intro x hx y hy hxy
    have px := Real.rpow_pos_of_pos (mem_Ioi.mp hx) (-1/b)
    have py := Real.rpow_pos_of_pos (mem_Ioi.mp hy) (-1/b)
    exact Real.rpow_le_rpow (hp _ px)
      (ha py px (Real.rpow_le_rpow_of_nonpos hx hxy hn)) hb.le
  · intro x hx y hy hxy
    have px := Real.rpow_pos_of_pos (mem_Ioi.mp hx) (-1/b)
    have py := Real.rpow_pos_of_pos (mem_Ioi.mp hy) (-1/b)
    change (ρ (y^(-1/b)))^b / y ≤ (ρ (x^(-1/b)))^b / x
    rw [eq y hy, eq x hx]
    exact Real.rpow_le_rpow (mul_nonneg py.le (hp _ py))
      (hm py px (Real.rpow_le_rpow_of_nonpos hx hxy hn)) hb.le
end
end Barza
