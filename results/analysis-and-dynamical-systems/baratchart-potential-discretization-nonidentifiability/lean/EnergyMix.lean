import Variation
import Mathlib.Data.ENNReal.Real
open scoped ENNReal
namespace GreenVariation
lemma mix_lt {I J S : ℝ≥0∞} (hI : I ≠ ∞) (hJ : J ≠ ∞) (hS : S ≠ ∞)
    (hj : J < I) : ∃ t : ℝ, 0<t ∧ t<1 ∧
    ENNReal.ofReal (1-t)^2*I + ENNReal.ofReal (2*t*(1-t))*J + ENNReal.ofReal t^2*S < I := by
  obtain ⟨t,ht,hu,h⟩ := decrease S.toReal ((ENNReal.toReal_lt_toReal hJ hI).mpr hj)
  have he := sub_pos.mpr hu
  refine ⟨t,ht,hu,?_⟩
  have ha : ENNReal.ofReal (1-t)^2*I ≠ ∞ := ENNReal.mul_ne_top (by simp) hI
  have hb : ENNReal.ofReal (2*t*(1-t))*J ≠ ∞ := ENNReal.mul_ne_top (by simp) hJ
  have hc : ENNReal.ofReal t^2*S ≠ ∞ := ENNReal.mul_ne_top (by simp) hS
  have hab := ENNReal.add_ne_top.mpr ⟨ha,hb⟩
  apply (ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.mpr ⟨hab,hc⟩) hI).mp
  rw [ENNReal.toReal_add hab hc, ENNReal.toReal_add ha hb]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal he.le,
    ENNReal.toReal_ofReal ht.le, ENNReal.toReal_ofReal (show 0 ≤ 2*t*(1-t) by positivity)]
  linarith only [h]
end GreenVariation
