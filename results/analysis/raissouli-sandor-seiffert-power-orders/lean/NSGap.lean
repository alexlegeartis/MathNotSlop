import Core
namespace Seiffert
lemma ns_gap {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) :
    (1-y/6+y^2/18)/(1+y/6-y^2/54)^2 < 1 / Real.sqrt (1+y) := by
  let D := 1+y/6-y^2/54
  let N := 1-y/6+y^2/18
  have hd : 0 < D := by unfold D; nlinarith
  have hr : 0 < Real.sqrt (1+y) := by positivity
  have he : 54^4*(D^4-(1+y)*N^2) = y^2*(2440692-1180980*y+102789*y^2-
      23328*y^3+270*y^4-36*y^5+y^6) := by unfold D N; ring
  have hp : 0 < 2440692-1180980*y+102789*y^2-23328*y^3+270*y^4-36*y^5+y^6 := by
    linarith [pow_le_one₀ (n:=3) hy.le hu, pow_le_one₀ (n:=5) hy.le hu,
      pow_nonneg hy.le 2, pow_nonneg hy.le 4, pow_nonneg hy.le 6]
  have hsq : (N * Real.sqrt (1+y))^2 < (D^2)^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith [mul_pos (pow_pos hy 2) hp]
  change N/D^2 < 1 / Real.sqrt (1+y)
  rw [div_lt_div_iff₀ (by positivity) hr, one_mul]
  exact lt_of_not_ge fun h => (not_le_of_gt hsq) (pow_le_pow_left₀ (sq_nonneg _) h 2)
end Seiffert
