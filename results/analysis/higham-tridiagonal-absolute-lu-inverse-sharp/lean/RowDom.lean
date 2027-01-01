import RowScale
open Matrix Finset
namespace Tridiag
theorem scaled_dom {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hd : RowDominant A) (hn : A.det ≠ 0) (k : ℕ) (hk : k < N) :
    |supRatio A k| + |subRatio A k|  ≤  1 := by
  let i : Fin N := ⟨k,hk⟩
  have hp := abs_pos.mpr (diag_nonzero hd hn i)
  have one (j : Fin N) (hj : j ≠ i) : |A i j|  ≤  |A i i| :=
    (single_le_sum (f:=fun t => |A i t|) (fun _ _ => abs_nonneg _)
      (show j ∈ univ.erase i from mem_erase.mpr ⟨hj,mem_univ _⟩)).trans (hd i)
  unfold supRatio subRatio
  split_ifs with h h'
  · let j : Fin N := ⟨k+1,h⟩
    let l : Fin N := ⟨k-1,by omega⟩
    have e : j ≠ l := by
      intro he
      have E := congrArg Fin.val he
      change k+1 = k-1 at E
      omega
    have sub : ({j,l} : Finset (Fin N)) ⊆ univ.erase i := by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      intro he
      rcases ht with e'|e'
      · have E := congrArg Fin.val (e'.symm.trans he)
        change k+1=k at E
        omega
      · have E := congrArg Fin.val (e'.symm.trans he)
        change k-1=k at E
        omega
    have H := (sum_le_sum_of_subset_of_nonneg (f:=fun t => |A i t|) sub
      (fun _ _ _ => abs_nonneg _)).trans (hd i)
    rw [sum_pair e] at H
    rw [abs_div,abs_div,abs_neg,abs_neg,←add_div,div_le_one hp]
    exact H
  · rw [abs_zero,add_zero,abs_div,abs_neg,div_le_one hp]
    exact one ⟨k+1,h⟩ (by intro he; have E := congrArg Fin.val he; change k+1 = k at E; omega)
  · rw [abs_zero,zero_add,abs_div,abs_neg,div_le_one hp]
    exact one ⟨k-1,by omega⟩ (by intro he; have E := congrArg Fin.val he; change k-1 = k at E; omega)
  · simp
end Tridiag
