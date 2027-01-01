import Factors
open Matrix Finset
namespace Tridiag
variable {N : ℕ} {a b : ℕ → ℝ}
private lemma two (f : Fin N → ℝ) (i j : Fin N) (hne : i ≠ j)
    (h : ∀ k, k ≠ i → k ≠ j → f k = 0) : ∑ k, f k = f i + f j := by
  rw [← sum_subset (show ({i,j} : Finset (Fin N)) ⊆ univ from subset_univ _) (by
    intro k _ hk
    simp at hk
    exact h k hk.1 hk.2), sum_pair hne]

lemma lower_row (a b : ℕ → ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    (lower N a b * M) i j = M i j + if h : 0 < i.val then
      -b i.val/pivot a b (i.val-1) * M ⟨i.val-1,by omega⟩ j else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · let p : Fin N := ⟨i.val-1,by omega⟩
    have hn : i ≠ p := by
      intro e
      have E:=congrArg Fin.val e
      dsimp [p] at E
      omega
    rw [two _ i p hn]
    · have hp : i.val=p.val+1 := by dsimp [p]; omega
      simp only [lower, if_neg hn, if_pos hp]
      simp [p]
    · intro k hk hk'
      have hn' : i.val ≠ k.val+1 := by
        intro e
        apply hk'
        apply Fin.ext
        dsimp [p]
        omega
      simp [lower,Ne.symm hk,hn']
  · rw [sum_eq_single i]
    · simp [lower]
    · intro k _ hk
      simp [lower,Ne.symm hk,show i.val ≠ k.val+1 by omega]
    · simp

lemma upper_row (a b : ℕ → ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    (upper N a b * M) i j = pivot a b i.val * M i j + if h : i.val+1 < N then
      -a i.val * M ⟨i.val+1,h⟩ j else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · let p : Fin N := ⟨i.val+1,h⟩
    have hn : i ≠ p := by
      intro e
      have E:=congrArg Fin.val e
      dsimp [p] at E
      omega
    rw [two _ i p hn]
    · simp only [upper, if_pos rfl, if_neg hn]
      simp [p]
    · intro k hk hk'
      have hn' : k.val ≠ i.val+1 := by
        intro e
        apply hk'
        exact Fin.ext e
      simp [upper,Ne.symm hk,hn']
  · rw [sum_eq_single i]
    · simp [upper]
    · intro k _ hk
      simp [upper,Ne.symm hk,show k.val ≠ i.val+1 by omega]
    · simp

theorem upper_inverse (hp : ∀ i < N, pivot a b i ≠ 0) :
    upper N a b * uInv N a b = 1 := by
  ext i j
  rw [upper_row,Matrix.one_apply]
  have hi := hp i.val i.isLt
  have hj := hp j.val j.isLt
  rcases lt_trichotomy i.val j.val with h|h|h
  · rw [dif_pos (by omega : i.val+1 < N),if_neg (by omega : i ≠ j)]
    simp only [uInv, if_pos h.le, if_pos (show i.val+1 ≤ j.val by omega)]
    rw [uChain_left h]
    field_simp
    <;> ring
  · obtain rfl := Fin.ext h
    rw [if_pos rfl]
    split_ifs <;> simp [uInv,uChain_self,hi]
  · rw [if_neg (by omega : i ≠ j)]
    split_ifs <;> simp [uInv,show ¬i.val ≤ j.val by omega,show ¬i.val+1 ≤ j.val by omega] <;> omega

theorem lower_inverse (a b : ℕ → ℝ) :
    lower N a b * lInv N a b = 1 := by
  ext i j
  rw [lower_row, Matrix.one_apply]
  rcases lt_trichotomy i.val j.val with h|h|h
  · rw [if_neg (by omega : i ≠ j)]
    split_ifs <;> simp [lInv,show ¬j.val ≤ i.val by omega,show ¬j.val ≤ i.val-1 by omega]
  · obtain rfl := Fin.ext h
    rw [if_pos rfl]
    split_ifs with hpos
    · simp [lInv,lChain_self,show ¬i.val ≤ i.val-1 by omega]
    · simp [lInv,lChain_self]
  · rw [dif_pos (by omega : 0 < i.val),if_neg (by omega : i ≠ j)]
    simp only [lInv,if_pos h.le,if_pos (show j.val ≤ i.val-1 by omega)]
    have he := lChain_right (a:=a) (b:=b) (show j.val ≤ i.val-1 by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i.val)] at he
    rw [he]
    ring
end Tridiag
