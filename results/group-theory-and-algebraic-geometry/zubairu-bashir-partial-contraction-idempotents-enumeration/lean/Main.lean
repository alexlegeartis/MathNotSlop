import ShapeSize
import Offsets
import SourceScope
import RankSeries
import ComputeWidth
import Table
import KernelExamples

namespace ZB
open PowerSeries Matrix
noncomputable section

/-- The actual transfer solution appearing in the generating function. -/
theorem tail_matrix {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (z : ι→ℕ) (v:R) :
    (fun i=>tailSeries z i v) = (transMat z v)⁻¹ *ᵥ (fun _=>oneSeries) :=
  solveTrans z v (fun i=>tailSeries z i v) (fun i=>tail_transfer z i v)

/-- Exact three-variable formal series: coefficient n, then coefficient r,
then coefficient k is the cardinality of the actual partial maps. -/
def E : PowerSeries (Polynomial (Polynomial ℕ)) :=
  countSeries Polynomial.X (Polynomial.C Polynomial.X)

theorem E_coeff (n r k : ℕ) :
    (((PowerSeries.coeff n E).coeff r).coeff k)=widthCount n r k := by
  rw [E,countSeries,coeff_mk,width_coeff]

theorem E_formula :
    E = oneSeries + PowerSeries.mk (fun n => ∑ D : Fin n, ∑ T : Shape D.val,
      PowerSeries.coeff n (piece T (Polynomial.X : Polynomial (Polynomial ℕ)) (Polynomial.C (Polynomial.X : Polynomial ℕ)))) :=
  exact_series _ _

theorem total_count (n : ℕ) : countRec n 1 1=Fintype.card (GoodMap n) := by
  rw [countRec_spec,count_one]

theorem source_printed_discrepancy :
    widthCount 4 2 3+widthCount 4 2 4 ≠ (4-1)^(4-2)+(4-2)^2*2^(4-3) := by
  rw [source4_high_width]
  decide

end
end ZB

#print axioms ZB.contract_comp
#print axioms ZB.idem_image_iff
#print axioms ZB.center_fixed
#print axioms ZB.firstEquiv
#print axioms ZB.tail_recurrence
#print axioms ZB.tail_zero
#print axioms ZB.splitEquiv
#print axioms ZB.occupied_merge
#print axioms ZB.placeEquiv
#print axioms ZB.shape_card
#print axioms ZB.shapes_total
#print axioms ZB.count_fixed_sets
#print axioms ZB.count_shapes
#print axioms ZB.count_series_coeff
#print axioms ZB.exact_series
#print axioms ZB.tail_matrix
#print axioms ZB.kernel_geom
#print axioms ZB.E_formula
#print axioms ZB.E_coeff
#print axioms ZB.width_coeff
#print axioms ZB.height_coeff
#print axioms ZB.height_shapes
#print axioms ZB.height_width_coeff
#print axioms ZB.height_le_width
#print axioms ZB.width_le_n
#print axioms ZB.height_identity
#print axioms ZB.count_n0
#print axioms ZB.height_zero
#print axioms ZB.rank_one_width
#print axioms ZB.oneTail
#print axioms ZB.twoTail
#print axioms ZB.rank_two_coeff
#print axioms ZB.recH_spec
#print axioms ZB.countRec_spec
#print axioms ZB.total_count
#print axioms ZB.recK_spec
#print axioms ZB.widthRec_spec
#print axioms ZB.count0_example
#print axioms ZB.count1_example
#print axioms ZB.count2_example
#print axioms ZB.count3_example
#print axioms ZB.count4_example
#print axioms ZB.count5_example
#print axioms ZB.source4_high_width
#print axioms ZB.source_printed_discrepancy
