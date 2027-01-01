import RankSeries
import Compute
namespace ZB
open Finset Polynomial
/-- Executable refinement of the recurrence to a prescribed number of selected
tail positions. The index k is the coefficient of the weight variable. -/
def recK {ι : Type*} [Fintype ι] (z : ι→ℕ) (i : ι) (m k : ℕ) : ℕ :=
  match k with
  | 0 => 1
  | k+1 => ∑ a : Fin m, ∑ j : ι, if Nat.dist (z i) (z j)≤a.val+1 then recK z j (m-(a.val+1)) k else 0
termination_by k

lemma recK_spec {ι : Type*} [Fintype ι] (z : ι→ℕ) (i : ι) (m k : ℕ) :
    recK z i m k=(tailPoly z i m (Polynomial.X : Polynomial ℕ)).coeff k := by
  induction k generalizing m i with
  | zero =>
    rw [recK,tail_recurrence,Polynomial.coeff_add,Polynomial.coeff_X_mul_zero,Polynomial.coeff_one_zero,add_zero]
  | succ k ih =>
    rw [recK,tail_recurrence,Polynomial.coeff_add,Polynomial.coeff_X_mul,Polynomial.coeff_one,if_neg (Nat.succ_ne_zero _),zero_add,Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases H : Nat.dist (z i) (z j)≤a.val+1
    · simp [H,ih]
    · simp [H]

/-- Executable bivariate coefficient formula for the actual maps. -/
def widthRec (n r k : ℕ) : ℕ :=
  ∑ S : Finset (Fin n),
    if h : S.Nonempty then
      if S.card=r ∧ r≤k then
        ∑ t : Fin (k-r+1), recK (label S) (lo S h) (leftLen S h) t.val *
          recK (label S) (hi S h) (rightLen S h) (k-r-t.val)
      else 0
    else if r=0 ∧ k=0 then 1 else 0

theorem widthRec_spec (n r k : ℕ) : widthRec n r k=widthCount n r k := by
  classical
  rw [← height_width_coeff,height_byFixed,Polynomial.finsetSum_coeff]
  unfold widthRec
  apply Finset.sum_congr rfl
  intro S hS
  by_cases h : S.Nonempty
  · rw [dif_pos h]
    by_cases hc : S.card=r
    · rw [if_pos hc,byFixed_nonempty S h,hc,Polynomial.coeff_X_pow_mul']
      by_cases hk : r≤k
      · rw [if_pos ⟨rfl,hk⟩,if_pos hk,Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro t ht
        rw [recK_spec,recK_spec]
      · simp [hk]
    · simp [hc]
  · have hs : S=∅ := Finset.not_nonempty_iff_eq_empty.mp h
    subst S
    rw [dif_neg (by simp),card_empty,byFixed_empty]
    by_cases hr : r=0 <;> by_cases hk : k=0 <;> simp [hr,hk,eq_comm,Polynomial.coeff_one]

lemma source4_width3 : widthCount 4 2 3=14 := by
  rw [← widthRec_spec]
  decide +kernel
lemma source4_width4 : widthCount 4 2 4=12 := by
  rw [← widthRec_spec]
  decide +kernel
theorem source4_high_width : widthCount 4 2 3+widthCount 4 2 4=26 := by
  rw [source4_width3,source4_width4]

end ZB
