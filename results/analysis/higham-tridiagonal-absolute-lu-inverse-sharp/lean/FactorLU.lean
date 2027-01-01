import FactorProof
open Matrix
namespace Tridiag
theorem factorLU {N : ℕ} {a b : ℕ → ℝ} (hp : ∀ i < N, pivot a b i ≠ 0) :
    lower N a b * upper N a b = normMatrix N a b := by
  ext i j
  rw [lower_row]
  by_cases hi : 0 < i.val
  · rw [dif_pos hi]
    let p : Fin N := ⟨i.val-1, by omega⟩
    have ep : p.val+1 = i.val := Nat.sub_add_cancel hi
    have ne : p ≠ i := by omega
    change upper N a b i j + -b i.val/pivot a b p.val * upper N a b p j = _
    by_cases he : i = j
    · subst j
      simp only [upper,normMatrix,if_pos rfl,if_neg ne,if_pos ep.symm]
      have hd := pivot_succ a b p.val
      rw [ep] at hd
      rw [hd]; simp only [if_true]; ring
    by_cases h : p = j
    · subst j
      simp only [upper,normMatrix,if_pos rfl,if_neg he,if_neg (show p.val ≠ i.val+1 by omega),if_pos ep.symm]
      simp only [if_true]
      have hz := hp p.val p.isLt
      field_simp
      <;> ring
    · have h1 : j.val ≠ p.val+1 := by omega
      have h2 : i.val ≠ j.val+1 := by omega
      simp [upper,normMatrix,he,h,h1,h2]
  · have hz : i.val = 0 := by omega
    rw [dif_neg hi]
    simp [upper,normMatrix,hz,pivot_zero]
end Tridiag
