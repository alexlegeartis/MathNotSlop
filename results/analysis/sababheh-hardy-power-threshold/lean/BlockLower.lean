import Core
namespace HardyPower
open scoped ENNReal
noncomputable section
lemma block_term_lower {a c L u d A:ℝ} (ha:0<a) (hc:0≤c) (hL:0≤L)
    (hu:L*c≤u) (hd:0<d) (hA:0<A) (hD:d≤2*A) :
    ENNReal.ofReal ((L^a/2)*c^a/A) ≤ ENNReal.ofReal (u^a/d) := by
  apply ENNReal.ofReal_le_ofReal
  have E : (L^a/2)*c^a/A=(L*c)^a/(2*A) := by rw [Real.mul_rpow hL hc];ring
  rw [E]
  exact (div_le_div_of_nonneg_left (Real.rpow_nonneg (mul_nonneg hL hc) _) hd hD).trans
    (div_le_div_of_nonneg_right (Real.rpow_le_rpow (mul_nonneg hL hc) hu ha.le) hd.le)
end
end HardyPower
