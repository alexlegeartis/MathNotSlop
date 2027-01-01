import Factors
open Matrix Finset
namespace Tridiag
noncomputable section
def sharpA (s : ℝ) (i : ℕ) := if i=0 then -s else 0
def sharpB (s : ℝ) (i : ℕ) := if i=1 then s else 0
lemma sharp_pivot (s : ℝ) (i : ℕ) : pivot (sharpA s) (sharpB s) i =
    if i=1 then 1+s^2 else 1 := by
  cases i with
  | zero => simp [pivot_zero]
  | succ i =>
    rw [pivot_succ]
    cases i <;> simp [sharpA,sharpB,pivot_zero] <;> ring

lemma sharp_pair {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs : 0 ≤ s) :
    let U := uInv N (sharpA s) (sharpB s)
    let L := lInv N (sharpA s) (sharpB s)
    let z : Fin N := ⟨0,by omega⟩
    (U*L) z z = 1/(1+s^2) ∧ (absM U*absM L) z z = (1+2*s^2)/(1+s^2) := by
  let z : Fin N := ⟨0,by omega⟩
  let o : Fin N := ⟨1,by omega⟩
  let U := uInv N (sharpA s) (sharpB s)
  let L := lInv N (sharpA s) (sharpB s)
  have hz : z ≠ o := by
    intro h
    have E:=congrArg Fin.val h
    norm_num [z,o] at E
  have E (f : Fin N → ℝ) (h : ∀ i : Fin N, 2 ≤ i.val → f i = 0) :
      ∑ i, f i = f z + f o := by
    rw [← sum_subset (show ({z,o} : Finset (Fin N)) ⊆ univ from subset_univ _) (by
      intro i _ hi
      simp only [mem_insert,mem_singleton] at hi
      apply h
      have h0 : i.val≠0 := fun he=>hi (Or.inl (Fin.ext he))
      have h1 : i.val≠1 := fun he=>hi (Or.inr (Fin.ext he))
      omega),sum_pair hz]
  have uu : U z z = 1 := by simp [U,uInv,z,uChain_self,pivot_zero]
  have ll : L z z = 1 := by simp [L,lInv,z,lChain_self]
  have uo : U z o = -s/(1+s^2) := by
    have hu := uChain_left (a:=sharpA s) (b:=sharpB s) (show (0:ℕ)<1 by decide)
    simp [U,uInv,z,o,hu,uChain_self,sharp_pivot,show sharpA s 0 = -s by rfl]
  have lo : L o z = s := by
    have hl := lChain_left (a:=sharpA s) (b:=sharpB s) (show (0:ℕ)<1 by decide)
    simp [L,lInv,z,o,hl,lChain_self,sharp_pivot,show sharpB s 1 = s by rfl]
  have uz (i : Fin N) (hi : 2 ≤ i.val) : U z i = 0 := by
    have hh : uChain (sharpA s) (sharpB s) 0 i.val = 0 := by
      unfold uChain
      exact prod_eq_zero (mem_Ico.mpr (show 0 ≤ (1:ℕ) ∧ 1 < i.val by omega))
        (by simp [sharpA])
    simp [U,z,uInv,hh]
  change (U*L) z z = _ ∧ (absM U*absM L) z z = _
  have hp : 0 < 1+s^2 := by positivity
  constructor
  · rw [Matrix.mul_apply, E _ (by intro i hi; simp [uz i hi]),uu,ll,uo,lo]
    field_simp
    <;> ring
  · rw [Matrix.mul_apply, E _ (by intro i hi; simp [absM,uz i hi])]
    simp only [absM,uu,ll,uo,lo,abs_div,abs_neg,abs_of_nonneg hs,abs_of_pos hp,abs_one]
    field_simp
    <;> ring
end
end Tridiag
