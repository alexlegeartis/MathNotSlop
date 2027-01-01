import RectangleComparison
open MeasureTheory Set
open scoped ENNReal
namespace Barza
noncomputable section
lemma rect_mass_scale {x y a : ℝ} (hx : 0 < x) (hy : 0 < y)
    {w : Point → ℝ} (ha : 0 < a) (hh : Homogeneous w (a-2))
    (hm : Measurable w) (hw : ∀ z ∈ Q, 0 ≤ w z) :
    mass w (rectangle x y) = ENNReal.ofReal (y^a) * mass w (rectangle (x/y) 1) := by
  have hd := div_pos hx hy
  rw [homogeneous_mass_radial (rectangle_domain hx hy) ha hh hm hw,
    homogeneous_mass_radial (rectangle_domain hd zero_lt_one) ha hh hm hw,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  have e : min x (y/t) = y * min (x/y) (1/t) := by
    rw [mul_min_of_nonneg _ _ hy.le, mul_div_cancel₀ _ hy.ne', ← mul_div_assoc, mul_one]
  dsimp only
  rw [rho_rectangle hx hy ht', rho_rectangle hd zero_lt_one ht', e,
    Real.mul_rpow hy.le (le_min hd.le (one_div_pos.mpr ht').le),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hy.le a)]
  congr 1
  ring

lemma ratio_height_one {x y a b p q : ℝ} (hy : 0 < y)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (scale : a/b = q/p)
    {u v : Point → ℝ}
    (hu : mass u (rectangle x y) = ENNReal.ofReal (y^a) * mass u (rectangle (x/y) 1))
    (hv : mass v (rectangle x y) = ENNReal.ofReal (y^b) * mass v (rectangle (x/y) 1)) :
    domainRatio u v p q (rectangle x y) = domainRatio u v p q (rectangle (x/y) 1) := by
  have e : a * (1/q) = b * (1/p) := by
    have H := (div_eq_div_iff hb.ne' hp.ne').mp scale
    field_simp
    nlinarith
  unfold domainRatio
  rw [hu,hv,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hy.le a),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hy.le b),
    Real.mul_rpow (Real.rpow_nonneg hy.le a) ENNReal.toReal_nonneg,
    Real.mul_rpow (Real.rpow_nonneg hy.le b) ENNReal.toReal_nonneg,
    ← Real.rpow_mul hy.le, ← Real.rpow_mul hy.le, e]
  exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos hy _).ne'
end
end Barza
