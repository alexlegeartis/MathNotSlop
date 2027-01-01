import ShapeCount
import Series
namespace ZB
open PowerSeries Finset
noncomputable section
variable {R : Type*} [CommSemiring R]

def tailSeries {ι : Type*} [Fintype ι] (z : ι→ℕ) (i : ι) (v:R) : PowerSeries R := PowerSeries.mk (fun m => tailPoly z i m v)
def oneSeries : PowerSeries R := PowerSeries.mk (fun _ => 1)
def countSeries (u v:R) : PowerSeries R := PowerSeries.mk (fun n => countPoly n u v)
def piece {D : ℕ} (T : Shape D) (u v:R) : PowerSeries R :=
  C ((u*v)^T.val.card) * (X^(D+1) * (tailSeries (label T.val) (lo T.val (shape_nonempty T)) v * tailSeries (label T.val) (hi T.val (shape_nonempty T)) v))

lemma piece_coeff_zero {D n : ℕ} (T : Shape D) (u v:R) (h : n≤D) : coeff n (piece T u v)=0 := by
  rw [piece,coeff_C_mul,coeff_X_pow_mul',if_neg (by omega),mul_zero]
lemma piece_coeff {D n : ℕ} (T : Shape D) (u v:R) (h : D<n) :
    coeff n (piece T u v)=∑ l : Fin (n-D), shapeTerm T l.val (n-1-D-l.val) u v := by
  rw [piece,coeff_C_mul,coeff_X_pow_mul',if_pos (by omega),coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [tailSeries,coeff_mk]
  have he : (n-(D+1)).succ=n-D := by omega
  rw [he,← Fin.sum_univ_eq_sum_range]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  unfold shapeTerm
  have E : n-(D+1)-l.val=n-1-D-l.val := by omega
  rw [E]

/-- Coefficientwise definition of the locally finite sum in the generating
function: all spans D≥n vanish from the coefficient of X^n. -/
theorem count_series_coeff (u v:R) (n : ℕ) :
    coeff n (countSeries u v)=1+∑ D : Fin n, ∑ T : Shape D.val, coeff n (piece T u v) := by
  rw [countSeries,coeff_mk,count_shapes]
  congr 1
  apply Finset.sum_congr rfl
  intro D hD
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T hT
  exact (piece_coeff T u v D.isLt).symm

theorem exact_series (u v:R) : countSeries u v = oneSeries + PowerSeries.mk (fun n => ∑ D : Fin n, ∑ T : Shape D.val, coeff n (piece T u v)) := by
  apply PowerSeries.ext
  intro n
  rw [map_add,oneSeries,coeff_mk,coeff_mk,count_series_coeff]

-- The coefficient of the scalar tail generating function satisfies the
-- transfer equation; the next module identifies its formal matrix inverse.
theorem tail_transfer {ι : Type*} [Fintype ι] (z : ι→ℕ) (i : ι) (v:R) :
    tailSeries z i v = oneSeries + C v * ∑ j : ι, kernel (Nat.dist (z i) (z j)) * tailSeries z j v :=
  transfer z (fun i m=>tailPoly z i m v) v (fun i m=>tail_recurrence z i m v) i

end
end ZB
