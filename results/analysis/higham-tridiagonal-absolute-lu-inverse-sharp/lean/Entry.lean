import SumDiag
import Mathlib.Algebra.BigOperators.Fin
open Matrix Finset
open scoped Matrix BigOperators
namespace Tridiag
noncomputable section

lemma sum_tail {N:ℕ} (h:Fin N) (f:ℕ→ℝ) :
    (∑ k:Fin N,if h.val ≤ k.val then f k.val else 0)=
    ∑ k∈range (N-h.val),f (h.val+k) := by
  rw [Fin.sum_univ_eq_sum_range (fun k:ℕ=>if h.val ≤ k then f k else 0)]
  rw [← sum_range_add_sum_Ico _ h.isLt.le]
  have E : (∑ k∈range h.val,if h.val ≤ k then f k else 0)=0 := by
    apply sum_eq_zero
    intro k hk
    simp [show ¬h.val ≤ k from not_le.mpr (mem_range.mp hk)]
  rw [E,zero_add]
  have E' : (∑ k∈Ico h.val N,if h.val ≤ k then f k else 0)=∑ k∈Ico h.val N,f k:=by
    apply sum_congr rfl
    intro k hk
    rw [if_pos (mem_Ico.mp hk).1]
  rw [E',sum_Ico_eq_sum_range]

lemma diag_signed {N:ℕ} (a b:ℕ→ℝ) (i:Fin N):
    (uInv N a b*lInv N a b) i i=gsum a b i.val (N-1-i.val):=by
  rw [Matrix.mul_apply]
  have E (k:Fin N) : uInv N a b i k*lInv N a b k i=
      if i.val ≤ k.val then term a b i.val k.val else 0 := by
    by_cases h:i.val ≤ k.val <;> simp [uInv,lInv,h,term]
  simp_rw [E]
  rw [sum_tail,gsum,show N-1-i.val+1=N-i.val by omega]

lemma diag_absolute {N:ℕ} (a b:ℕ→ℝ) (i:Fin N):
    (absM (uInv N a b)*absM (lInv N a b)) i i=
      ∑ k∈range (N-i.val),|term a b i.val (i.val+k)|:=by
  rw [Matrix.mul_apply]
  have E (k:Fin N) : absM (uInv N a b) i k*absM (lInv N a b) k i=
      if i.val ≤ k.val then |term a b i.val k.val| else 0 := by
    by_cases h:i.val ≤ k.val <;> simp [absM,uInv,lInv,h,term,abs_mul]
  simp_rw [E]
  exact sum_tail i (fun k=>|term a b i.val k|)

lemma strict_diag {N:ℕ} {a b:ℕ→ℝ} (hd:∀ i,|a i|+|b i|<1) (i:Fin N):
    (absM (uInv N a b)*absM (lInv N a b)) i i≤3*|(uInv N a b*lInv N a b) i i|:=by
  rw [diag_absolute,diag_signed,abs_of_pos (gsum_pos hd _ _)]
  have H := diagonal_sum_bound hd i.val (N-1-i.val)
  rw [show N-1-i.val+1=N-i.val by omega] at H
  exact H

/-- All entries are a scalar chain multiple of the corresponding diagonal
sum, including a zero product whenever one link vanishes. -/
theorem chain_entry {N:ℕ} (a b:ℕ→ℝ) (i j:Fin N) :
    let h:=max i j
    let c:=uChain a b i.val h.val*lChain a b j.val h.val
    (uInv N a b*lInv N a b) i j=c*(uInv N a b*lInv N a b) h h ∧
    (absM (uInv N a b)*absM (lInv N a b)) i j=
      |c| *(absM (uInv N a b)*absM (lInv N a b)) h h := by
  let h:=max i j
  let c:=uChain a b i.val h.val*lChain a b j.val h.val
  have hi : i ≤ h := le_max_left _ _
  have hj : j ≤ h := le_max_right _ _
  have hi' : i.val ≤ h.val := hi
  have hj' : j.val ≤ h.val := hj
  have E (k:Fin N) : uInv N a b i k*lInv N a b k j=
      c*(uInv N a b h k*lInv N a b k h) := by
    by_cases hk:h ≤ k
    · have hk' : h.val ≤ k.val:=hk
      have hh1 : i.val ≤ k.val:=hi'.trans hk'
      have hh2 : j.val ≤ k.val:=hj'.trans hk'
      simp only [uInv,lInv,if_pos hk',if_pos hh1,if_pos hh2,c]
      rw [←uChain_concat (a:=a) (b:=b) hi' hk',←lChain_concat (a:=a) (b:=b) hj' hk']
      ring
    · have hk' : ¬h.val ≤ k.val:=hk
      have H : ¬i ≤ k ∨ ¬j ≤ k := by
        by_contra! hh
        exact hk (max_le hh.1 hh.2)
      rcases H with hiK|hjK
      · have hk1:¬i.val ≤ k.val:=hiK
        simp [uInv,lInv,hk',hk1]
      · have hk2:¬j.val ≤ k.val:=hjK
        simp [uInv,lInv,hk',hk2]
  change (uInv N a b*lInv N a b) i j=c*(uInv N a b*lInv N a b) h h ∧
    (absM (uInv N a b)*absM (lInv N a b)) i j=|c| *(absM (uInv N a b)*absM (lInv N a b)) h h
  constructor
  · rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _=>E k
  · rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [absM,←abs_mul]
    rw [E,abs_mul]

theorem strict_entry {N:ℕ} {a b:ℕ→ℝ} (hd:∀ i,|a i|+|b i|<1) (i j:Fin N) :
    (absM (uInv N a b)*absM (lInv N a b)) i j≤
      3*|(uInv N a b*lInv N a b) i j|:=by
  obtain ⟨H,G⟩:=chain_entry a b i j
  let h:=max i j
  let c:=uChain a b i.val h.val*lChain a b j.val h.val
  change _ = c * _ at H
  change _ = |c| * _ at G
  rw [G,H,abs_mul c ((uInv N a b*lInv N a b) h h)]
  calc
    _ ≤ |c| * (3*|(uInv N a b*lInv N a b) h h|) :=
      mul_le_mul_of_nonneg_left (strict_diag hd h) (abs_nonneg c)
    _ = _ := by ring

lemma lower_entry {N:ℕ} (U L:Matrix (Fin N) (Fin N) ℝ) (i j:Fin N):
    |(U*L) i j|≤(absM U*absM L) i j:=by
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [absM,←abs_mul]
  exact Finset.abs_sum_le_sum_abs _ _
end
end Tridiag
