import MinQuadFinish
import StripBudget

namespace OSP.Kuperberg
open MeasureTheory Set KuperbergQuadrilateral

def NormalizedBound : Prop :=
  ∀ (K : Set (ℝ × ℝ)), IsPlanarConvexBody K →
    unitSquare ⊆ K → (∀ p ∈ K, |p.1| ≤ 1 ∨ |p.2| ≤ 1) →
    (∀ a b c d : ℝ × ℝ,
      K ⊆ convexHull ℝ ({a,b,c,d} : Set (ℝ × ℝ)) → 8 ≤ quadArea a b c d) →
    M < (volume K).toReal

theorem kuperberg_from_normalized (H : NormalizedBound)
    {K : Set (ℝ × ℝ)} (hK : IsPlanarConvexBody K) :
    ∃ a b c d : ℝ × ℝ, K ⊆ convexHull ℝ ({a,b,c,d} : Set (ℝ × ℝ)) ∧
      volume (convexHull ℝ ({a,b,c,d} : Set (ℝ × ℝ))) <
        ENNReal.ofReal (320/227) * volume K := by
  have hp := volume_body_pos hK
  have hfinite : volume K ≠ ⊤ := ne_of_lt hK.2.1.measure_lt_top
  have hpReal : 0 < (volume K).toReal := ENNReal.toReal_pos (ne_of_gt hp) hfinite
  have hpProd : 0 ≤ (320/227:ℝ) * (volume K).toReal := by positivity
  have hmul : ENNReal.ofReal ((320/227:ℝ) * (volume K).toReal) =
       ENNReal.ofReal (320/227) * volume K := by
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤320/227),ENNReal.ofReal_toReal hfinite]
  rcases normalized_reduction_or_triangle hK with ⟨a,b,c,d,hsub,hvol⟩ |
    ⟨K',q,hq,hK',heq,hbox,hcross,hmin,a,b,c,d,hsub,hvol⟩
  · refine ⟨a,b,c,d,hsub,hvol.trans_lt ?_⟩
    calc
      volume K = ENNReal.ofReal (volume K).toReal := (ENNReal.ofReal_toReal hfinite).symm
      _ < ENNReal.ofReal ((320/227:ℝ) * (volume K).toReal) := ?_
      _ = _ := hmul
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    have hgap := mul_pos (show (0:ℝ)<320/227-1 by norm_num) hpReal
    linarith only [hgap]
  · have hh := H K' hK' hbox hcross hmin
    rw [heq,ENNReal.toReal_mul,ENNReal.toReal_ofReal hq.le] at hh
    refine ⟨a,b,c,d,hsub,?_⟩
    rw [hvol,←hmul]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    apply (div_lt_iff₀ hq).mpr
    unfold M at hh
    linarith only [hh]
#print axioms kuperberg_from_normalized
end OSP.Kuperberg
