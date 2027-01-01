import Model
open Matrix Finset
namespace Tridiag
variable {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
lemma diag_nonzero (hd : RowDominant A) (hn : A.det ≠ 0) (i : Fin N) : A i i ≠ 0 := by
  intro he
  apply hn
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  by_cases hj : j = i
  · exact hj.symm ▸ he
  have hb := Finset.single_le_sum (f:=fun k => |A i k|) (fun k _ => abs_nonneg _)
    (show j ∈ univ.erase i from mem_erase.mpr ⟨hj,mem_univ _⟩)
  exact abs_nonpos_iff.mp (by simpa [he] using hb.trans (hd i))

noncomputable def supRatio (A : Matrix (Fin N) (Fin N) ℝ) (i : ℕ) :=
  if h : i+1 < N then -A ⟨i,by omega⟩ ⟨i+1,h⟩ / A ⟨i,by omega⟩ ⟨i,by omega⟩ else 0
noncomputable def subRatio (A : Matrix (Fin N) (Fin N) ℝ) (i : ℕ) :=
  if h : 0 < i ∧ i < N then -A ⟨i,h.2⟩ ⟨i-1,by omega⟩ / A ⟨i,h.2⟩ ⟨i,h.2⟩ else 0

theorem row_scale (hd : RowDominant A) (hn : A.det ≠ 0) (ht : IsTridiagonal A) :
    A = Matrix.diagonal (fun i => A i i) * normMatrix N (supRatio A) (subRatio A) := by
  ext i j
  rw [Matrix.diagonal_mul]
  have hi := diag_nonzero hd hn i
  by_cases eq : i = j
  · subst j; simp [normMatrix]
  by_cases h : j.val = i.val+1
  · have hh : i.val+1 < N := by omega
    rw [normMatrix,if_neg eq,if_pos h,supRatio,dif_pos hh]
    have e : (⟨i.val+1,hh⟩ : Fin N) = j := Fin.ext h.symm
    rw [e]
    simp [hi]
    <;> field_simp
  by_cases h' : i.val = j.val+1
  · have hh : 0 < i.val ∧ i.val < N := by omega
    rw [normMatrix,if_neg eq,if_neg h,if_pos h',subRatio,dif_pos hh]
    have e : (⟨i.val-1,by omega⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
    rw [e]
    simp [hi]
    <;> field_simp
  simp [normMatrix,eq,h,h',ht i j eq h h']

theorem scaled_det (hd : RowDominant A) (hn : A.det ≠ 0) (ht : IsTridiagonal A) :
    (normMatrix N (supRatio A) (subRatio A)).det ≠ 0 := by
  intro hz
  apply hn
  calc
    _ = _ := congrArg Matrix.det (row_scale hd hn ht)
    _ = 0 := by rw [Matrix.det_mul,hz,mul_zero]
end Tridiag
