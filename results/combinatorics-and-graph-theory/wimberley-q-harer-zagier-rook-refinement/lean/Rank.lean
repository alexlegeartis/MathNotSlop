import Formula
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Field.GeomSum
namespace WQ
open Finset
lemma rank_sum (q : ℝ) (S : Finset ℕ) :
    ∑ j ∈ S, q ^ ((S.filter (fun k => j < k)).card) = ∑ i ∈ range S.card, q^i := by
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => (lt_irrefl a) (ha a h)
    have he : (insert a s).filter (fun k => a < k) = s := by
      rw [filter_insert,if_neg (lt_irrefl _),filter_true_of_mem ha]
    rw [sum_insert hn,he,card_insert_of_notMem hn,sum_range_succ,← ih,add_comm]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [filter_insert,if_neg (ha j hj).not_gt]
lemma rank_qnum {q : ℝ} (hu : q < 1) (S : Finset ℕ) :
    ∑ j ∈ S, q ^ ((S.filter (fun k => j < k)).card) = qnum q S.card := by
  rw [rank_sum,geom_sum_eq hu.ne,qnum,← neg_div_neg_eq]
  simp only [neg_sub]
end WQ
