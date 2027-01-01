import KX
namespace ExpStar
theorem kx_counterexample :
    Majorized (tr 0 5 6) (tr 0 2 9) ∧
    ¬Star (tr 0 5 6) (tr 0 2 9) ∧ ¬Star (tr 0 2 9) (tr 0 5 6) := by
  refine ⟨⟨tr_mono (by norm_num) (by norm_num) (by norm_num), ?_, ?_, ?_⟩, kx_incomparable⟩
  · intro i j hij
    have h : i.val ≤ j.val := hij
    have hj : j.val < 3 := j.isLt
    unfold tr
    split_ifs <;> first | omega | norm_num
  · rw [tr_sum, tr_sum]; ring
  · intro k _
    rw [tr_prefix, tr_prefix]
    split_ifs <;> first | omega | linarith
end ExpStar
