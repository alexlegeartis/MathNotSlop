import RankTwo
import Height
namespace ZB
open Finset PowerSeries
noncomputable section

variable {R : Type*} [CommRing R]

lemma end_card (D : ℕ) (hD : 0<D) : (endShape D).val.card=2 := by
  have he : (0:Fin (D+1))≠Fin.last D := by
    intro e
    have H := congrArg Fin.val e
    simp at H
    omega
  simp [endShape,he]

lemma end_piece (D : ℕ) (hD : 0<D) (u v:R) :
    piece (endShape D) u v=C ((u*v)^2)*(X^(D+1)*tailSeries (endLabels D) 0 v ^ 2) := by
  unfold piece
  rw [end_card D hD,← end_lo D hD,← end_hi D hD,end_series D hD v 0,
    end_series D hD v 1,end_series_same D hD v]
  simp only [pow_two]

theorem rank_two_coeff (n : ℕ) (v:R) :
    heightPoly n 2 v = ∑ D : Fin n, if 0<D.val then
      coeff n (C (v^2)*(X^(D.val+1)*tailSeries (endLabels D.val) 0 v ^ 2)) else 0 := by
  classical
  rw [height_shapes]
  simp only [Nat.reduceEqDiff,if_false,zero_add]
  apply Finset.sum_congr rfl
  intro D hD'
  by_cases hD : 0<D.val
  · rw [if_pos hD,Finset.sum_comm]
    rw [Finset.sum_eq_single (endShape D.val)]
    · simp only [end_card D.val hD,if_true]
      rw [← piece_coeff (endShape D.val) 1 v D.isLt,end_piece D.val hD,one_mul]
    · intro T ht hne
      apply Finset.sum_eq_zero
      intro l hl
      apply if_neg
      intro hc
      exact hne ((shape_two T hD).mp hc)
    · simp
  · rw [if_neg hD]
    apply Finset.sum_eq_zero
    intro l hl
    apply Finset.sum_eq_zero
    intro T ht
    apply if_neg
    intro hc
    exact hD (shape_two_span T hc)

theorem height_zero (n : ℕ) (v:R) : heightPoly n 0 v=1 := by
  classical
  rw [height_byFixed,Finset.sum_eq_single ∅]
  · simp
  · intro S hS hne
    simp [Finset.card_eq_zero,hne]
  · simp

theorem height_width_coeff (n r k : ℕ) :
    (heightPoly n r (Polynomial.X : Polynomial ℕ)).coeff k=widthCount n r k := by
  rw [← height_coeff, width_coeff]

end
end ZB
