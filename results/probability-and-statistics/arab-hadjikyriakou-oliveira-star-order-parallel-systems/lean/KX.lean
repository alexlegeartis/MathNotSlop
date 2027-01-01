import Witness
namespace ExpStar
/-- Both directions fail on Kochar–Xu (2011), Example 3.1 itself. -/
theorem kx_incomparable :
    ¬Star (tr 0 5 6) (tr 0 2 9) ∧ ¬Star (tr 0 2 9) (tr 0 5 6) := by
  refine endpoint_products (tr_pos (by norm_num) (by norm_num))
    (tr_pos (by norm_num) (by norm_num)) (b:=1) (by norm_num) ?_ 0 ?_ ?_ ?_
  · intro i
    unfold tr
    split_ifs <;> norm_num
  · rw [ratesProd, ratesProd, tr_prod, tr_prod]; norm_num
  · rw [ratesSum, ratesSum, tr_sum, tr_sum]; norm_num
  · rw [ratesProd, ratesProd, tr_prod, tr_prod]
    norm_num [tr]
end ExpStar
