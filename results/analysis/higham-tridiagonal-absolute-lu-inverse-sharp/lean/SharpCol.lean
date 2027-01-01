import Sharp
open Matrix Finset
namespace Tridiag
lemma sharp_col_signed {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (i : Fin N) :
    let U := uInv N (sharpA s) (sharpB s)
    let L := lInv N (sharpA s) (sharpB s)
    let z : Fin N := ⟨0,by omega⟩
    |(U*L) i z| ≤ 1/(1+s^2) := by
  let z : Fin N := ⟨0,by omega⟩
  let o : Fin N := ⟨1,by omega⟩
  let U := uInv N (sharpA s) (sharpB s)
  let L := lInv N (sharpA s) (sharpB s)
  change |(U*L) i z| ≤ _
  have hp : 0 < 1+s^2 := by positivity
  by_cases hi : i=z
  · subst i
    rw [(sharp_pair hN hs).1,abs_of_pos (one_div_pos.mpr hp)]
  have hi' : 0 < i.val := by
    by_contra! h
    exact hi (Fin.ext (by change i.val=0; omega))
  have E : (U*L) i z = U i o * L o z := by
    rw [Matrix.mul_apply,sum_eq_single o]
    · intro j _ hj
      by_cases hj0 : j.val = 0
      · have hz : U i j = 0 := if_neg (by omega : ¬ i.val ≤ j.val)
        rw [hz,zero_mul]
      have h2 : 2 ≤ j.val := by
        have h1 : j.val ≠ 1 := fun e => hj (Fin.ext e)
        omega
      have hl : lChain (sharpA s) (sharpB s) 0 j.val = 0 := by
        unfold lChain
        apply prod_eq_zero (mem_Ico.mpr (show 0 ≤ (1:ℕ) ∧ 1 < j.val by omega))
        simp [sharpB]
      simp [L,lInv,z,hl]
    · simp
  rw [E]
  by_cases h : i=o
  · subst i
    have hl := lChain_left (a:=sharpA s) (b:=sharpB s) (show (0:ℕ)<1 by decide)
    have hL : L o z = s := by
      simp [L,lInv,z,o,hl,lChain_self,sharp_pivot,show sharpB s 1 = s by rfl]
    have hU : U o o = 1/(1+s^2) := by simp [U,uInv,o,uChain_self,sharp_pivot]
    rw [hL,hU,abs_mul,abs_of_nonneg hs,abs_of_pos (one_div_pos.mpr hp)]
    exact mul_le_of_le_one_right (one_div_pos.mpr hp).le hu
  · have hn : ¬ i.val ≤ o.val := by
      have h1 : i.val ≠ 1 := fun e => h (Fin.ext e)
      change ¬i.val ≤ 1
      omega
    have hz : U i o = 0 := if_neg hn
    rw [hz,zero_mul,abs_zero]
    exact (one_div_pos.mpr hp).le
end Tridiag
