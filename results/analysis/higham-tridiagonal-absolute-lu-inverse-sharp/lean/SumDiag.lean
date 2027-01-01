import Factors
import Return
import Variation
open Finset
namespace Tridiag
noncomputable section

/-- The diagonal contribution of the k-th rank-one inverse summand. -/
def term (a b:ℕ→ℝ) (i j:ℕ) : ℝ :=
  (uChain a b i j/pivot a b j)*lChain a b i j
def gsum (a b:ℕ→ℝ) (i m:ℕ) : ℝ := ∑ k∈range (m+1),term a b i (i+k)

lemma term_self (a b:ℕ→ℝ) (i:ℕ) : term a b i i=1/pivot a b i := by
  simp [term,uChain_self,lChain_self]
lemma term_left {a b:ℕ→ℝ} {i j:ℕ} (h:i<j):
    term a b i j=(pair a b i/(pivot a b i)^2)*term a b (i+1) j:=by
  unfold term
  rw [uChain_left h,lChain_left h]
  simp only [pair,div_eq_mul_inv,inv_pow,pow_two]
  ring

lemma gsum_zero (a b:ℕ→ℝ) (i:ℕ) : gsum a b i 0=1/pivot a b i := by
  simp [gsum,term_self]

lemma gsum_rec (a b:ℕ→ℝ) (i m:ℕ):
    gsum a b i (m+1)=1/pivot a b i+(pair a b i/(pivot a b i)^2)*gsum a b (i+1) m:=by
  unfold gsum
  rw [sum_range_succ' _ (m+1)]
  simp only [Nat.add_zero,term_self,Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [term_left (by omega : i < i+(j+1)),show i+(j+1)=i+1+j by omega]

lemma gsum_succ_diff (a b:ℕ→ℝ) (i m:ℕ):
    gsum a b i (m+1)-gsum a b i m=term a b i (i+(m+1)):=by
  unfold gsum
  rw [sum_range_succ]
  ring

lemma reciprocal_step {d p r:ℝ} (hd:0<d) (hr:0<1-r)
    (h1:0<1-p/d-r) (h2:0<d-p/(1-r)) :
    1/d+(p/d^2)*(1/(1-p/d-r))=1/(d-p/(1-r)):=by
  have E : -p+d-d*r ≠ 0 := by
    have H := mul_pos hd h1
    have hh : d*(1-p/d-r) = -p+d-d*r := by field_simp [hd.ne']; ring
    rw [hh] at H
    exact H.ne'
  field_simp [hd.ne',hr.ne',h1.ne',h2.ne']
  ring_nf
  field_simp [E]
  ring

/-- Diagonal inverse of the leading block rooted at i,
expressed by the left pivot and the right continued fraction. -/
theorem gsum_recip {a b:ℕ→ℝ} (hd:∀ i,|a i|+|b i|<1) (i m:ℕ) :
    gsum a b i m=1/(pivot a b i-rightRet (pair a b) i m):=by
  induction m generalizing i with
  | zero => simp [gsum_zero,rightRet]
  | succ m ih =>
    rw [gsum_rec,ih (i+1),rightRet]
    have h1 := pivot_right_pos hd (i+1) m
    rw [pivot_succ] at h1 ⊢
    have h2 := pivot_right_pos hd i (m+1)
    rw [rightRet] at h2
    exact reciprocal_step (strict_pivot hd i) (rightRet_den hd (i+1) m)
      (by simpa [pair] using h1) h2

lemma gsum_pos {a b:ℕ→ℝ} (hd:∀ i,|a i|+|b i|<1) (i m:ℕ):0<gsum a b i m:=by
  rw [gsum_recip hd]; exact one_div_pos.mpr (pivot_right_pos hd i m)

/-- Scalar variation bound for a diagonal inverse entry. -/
theorem diagonal_sum_bound {a b:ℕ→ℝ} (hd:∀ i,|a i|+|b i|<1) (i m:ℕ) :
    (∑ k∈range (m+1),|term a b i (i+k)| )≤3*gsum a b i m := by
  let r (k:ℕ):=leftRet a b i+rightRet (pair a b) i k
  let V (k:ℕ):=|leftRet a b i|+posRet a b i k
  have h0 : |r 0|≤V 0 := by simp [r,V,rightRet,posRet_zero]
  have hv (k:ℕ) (hk:k<m) : |r (k+1)-r k|≤V (k+1)-V k := by
    simpa [r,V,add_sub_add_left_eq_sub] using return_inc hd i k
  have hn : V m<1 := by unfold V; linarith [strict_left hd i,(posRet_bounds hd i m).2,hd i]
  have H := SignedVar.variation r V m h0 hv hn
  have E (k:ℕ):SignedVar.G (r k)=gsum a b i k:=by
    rw [gsum_recip hd]
    unfold SignedVar.G r pivot
    congr 1
    ring
  simp_rw [E,gsum_succ_diff] at H
  rw [sum_range_succ' _ m,Nat.add_zero,term_self,abs_of_pos (one_div_pos.mpr (strict_pivot hd i)),←gsum_zero]
  linarith
end
end Tridiag
