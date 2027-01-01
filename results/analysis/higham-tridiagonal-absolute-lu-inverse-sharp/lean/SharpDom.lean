import Sharp
open Matrix Finset
namespace Tridiag

private lemma one_hit {N : ℕ} (T : Finset (Fin N)) (P : Fin N → Prop)
    [DecidablePred P] (h : ∀ i j, P i → P j → i = j) (c : ℝ) :
    (∑ j ∈ T, if P j then |c| else 0) ≤ |c| := by
  by_cases e : ∃ j ∈ T, P j
  · obtain ⟨j,hj,hp⟩ := e
    rw [sum_eq_single_of_mem j hj (by
      intro k _ hkj
      exact if_neg (fun hk => hkj (h k j hk hp))),if_pos hp]
  · rw [sum_eq_zero (fun j hj => if_neg (fun hp => e ⟨j,hj,hp⟩))]
    exact abs_nonneg _

lemma normalMatrix_row_bound {N : ℕ} (a b : ℕ → ℝ) (i : Fin N) :
    (∑ j ∈ univ.erase i, |normMatrix N a b i j|) ≤ |a i.val| + |b i.val| := by
  refine le_trans ?_ (add_le_add
    (one_hit (univ.erase i) (fun j => j.val = i.val+1)
      (by intro j k hj hk; exact Fin.ext (hj.trans hk.symm)) (a i.val))
    (one_hit (univ.erase i) (fun j => i.val = j.val+1)
      (by intro j k hj hk; exact Fin.ext (Nat.succ.inj (hj.symm.trans hk))) (b i.val)))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  have hn : i ≠ j := (mem_erase.mp hj).1.symm
  simp only [normMatrix,if_neg hn]
  split_ifs <;> simp [abs_nonneg]

lemma sharp_strict {N : ℕ} {s : ℝ} (h : 0 ≤ s) (h' : s < 1) :
    StrictRowDominant (normMatrix N (sharpA s) (sharpB s)) := by
  intro i
  refine lt_of_le_of_lt (normalMatrix_row_bound _ _ i) ?_
  simp only [normMatrix,if_true,abs_one,sharpA,sharpB]
  split_ifs <;> simp_all only [abs_neg,abs_zero,abs_of_nonneg h,zero_add,add_zero] <;> first | omega | linarith
end Tridiag
