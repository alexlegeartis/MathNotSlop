import FlatHull
import Critical
import Positive

namespace RH
open MeasureTheory Set
open scoped ENNReal

theorem klein_image_hull {m:ℕ} (F:Set (V m)) :
    klein '' hull F=kleinHull (idealCoords F):=by
  ext z
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact (klein_hull_iff hp.1).mp hp
  · intro hz
    have H:=kleinInv_pos hz.1
    have E:=klein_kleinInv hz.1
    refine ⟨kleinInv z,(klein_hull_iff H).mpr ?_,E⟩
    rw [E]
    exact hz

theorem model_identification {m:ℕ} (D:Family m) :
    flat '' (klein '' hull (Fset D)) =
      Metric.ball (0:Euc m) 1 ∩ convexHull ℝ (euclidIdeal D):=by
  rw [klein_image_hull,flat_hull (show IsCompact (idealCoords (Fset D)) from idealSet_compact D)]
  rfl

/-- All positive odd-dimensional cases, in the actual hyperbolic
    upper half-space volume model and the corresponding Euclidean Klein ball.
    The input is precisely classical separated self-similar IFS existence
    and Hausdorff dimension (Hutchinson 1981). -/
theorem rivin_full (I:HutchinsonInput) (m:ℕ) (hm:0<m) :
    ∃ D:Family m,
      IsCompact (euclidIdeal D) ∧
      euclidIdeal D⊆Metric.sphere (0:Euc m) 1 ∧
      HasDim (euclidIdeal D) (m:ℝ) ∧
      Measure.hausdorffMeasure (m:ℝ) (euclidIdeal D)=0 ∧
      flat '' (klein '' hull (Fset D)) =
        Metric.ball (0:Euc m) 1 ∩ convexHull ℝ (euclidIdeal D) ∧
      0<hvol m (hull (Fset D)) ∧ hvol m (hull (Fset D))<⊤ ∧
      (interior (hull (Fset D))).Nonempty ∧
      finiteLimit (Fset D)=finiteIdeal (Fset D) ∧
      (∀ R:ℝ,∃ p∈hull (Fset D),R<p.2):=by
  obtain ⟨D⟩:=family_exists I hm
  exact ⟨D,euclidIdeal_compact D,euclidIdeal_sphere D,euclidIdeal_dim D hm,
    euclidIdeal_critical_zero D hm,model_identification D,
    hull_positive_measure D hm,finite_hull D hm,hull_interior D hm,
    finiteLimit_eq D,infinity_limit D⟩

#print axioms rivin_full
#print axioms flat_card
#print axioms euclidIdeal_dim
#print axioms euclidIdeal_critical_zero
#print axioms finite_hull
#print axioms hull_positive_measure
#print axioms hull_interior
#print axioms finiteLimit_eq
#print axioms infinity_limit
#print axioms model_identification
#print axioms supportHull_eq
#print axioms compact_convexHull
#print axioms klein_hull_iff
#print axioms kleinInv_klein
#print axioms klein_kleinInv
#print axioms fractal_exists
#print axioms word_cover
#print axioms componentDepth_budget
end RH
