import CutoffRec
import Telescope
import Mathlib.Algebra.BigOperators.Intervals

noncomputable section
open Finset
open scoped BigOperators
namespace Readdy

-- Reverse the finite binomial sum around its largest index, so the weights
-- have consecutive ratio at most 1/r. k is the actual positive cutoff.
def revWeight (r : ℝ) (n k i : ℕ) : ℝ := ((n-1-i).choose (k-1):ℝ)*r^(n-k-i)
lemma revWeight_nonneg {r : ℝ} (hr : 0≤r) (n k i : ℕ) : 0≤revWeight r n k i := by
  unfold revWeight; positivity
lemma revWeight_last (r : ℝ) {n k : ℕ} (hk : 0<k) (hkn : k≤n) :
    revWeight r n k (n-k)=1 := by
  unfold revWeight
  rw [show n-1-(n-k)=k-1 by omega,Nat.choose_self,Nat.cast_one,Nat.sub_self,pow_zero,mul_one]
lemma revWeight_shift {r : ℝ} (hr : 0≤r) {n k i : ℕ} (hi : i<n-k) :
    r*revWeight r n k (i+1)≤revWeight r n k i := by
  unfold revWeight
  have h : n-k-i = (n-k-(i+1))+1 := by omega
  rw [h,pow_succ]
  calc
    _ = (r^(n-k-(i+1)) * r)*((n-1-(i+1)).choose (k-1):ℝ) := by ring
    _ ≤ (r^(n-k-(i+1)) * r)*((n-1-i).choose (k-1):ℝ) := mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.choose_le_choose (k-1) (show n-1-(i+1)≤n-1-i by omega)) (by positivity)
    _ = _ := by ring

lemma rev_sums {r : ℝ} (hr : 0<r) {n k : ℕ} (hk : 0<k) (hkn : k<n) :
    0<∑ i∈range (n-k+1),revWeight r n k i ∧
    0<∑ i∈range (n-k+1),(i:ℝ)*revWeight r n k i ∧
    (r-1)*(∑ i∈range (n-k+1),(i:ℝ)*revWeight r n k i) < ∑ i∈range (n-k+1),revWeight r n k i := by
  have hl := revWeight_last r hk hkn.le
  have ht : 0<revWeight r n k (n-k) := by rw [hl]; norm_num
  have hm : n-k∈range (n-k+1) := mem_range.mpr (by omega)
  have h1 := single_le_sum (f:=revWeight r n k) (fun i _=>revWeight_nonneg hr.le n k i) hm
  have h2 := single_le_sum (f:=fun i : ℕ=>(i:ℝ)*revWeight r n k i)
    (fun i _=>mul_nonneg (Nat.cast_nonneg _) (revWeight_nonneg hr.le n k i)) hm
  refine ⟨ht.trans_le h1,?_,shift_bound (revWeight r n k) r (n-k) ht (fun i hi=>revWeight_shift hr.le hi)⟩
  have H : 0<((n-k:ℕ):ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hkn)
  exact (mul_pos H ht).trans_le h2

-- One term of the difference identity, obtained by clearing k and r.
-- No negative powers appear, including at the first nonzero binomial term.
lemma diff_term (r : ℝ) (j l : ℕ) :
    ((l+1:ℕ):ℝ)*r*((r-1)*(j.choose (l+1):ℝ)*r^(j-(l+1))-(j.choose l:ℝ)*r^(j-l)) =
      (j.choose l:ℝ)*r^(j-l)*((r-1)*((j:ℝ)-(l:ℝ))-r*((l+1:ℕ):ℝ)) := by
  by_cases hj : j<l
  · rw [Nat.choose_eq_zero_of_lt hj,Nat.choose_eq_zero_of_lt (by omega : j<l+1)]; simp
  by_cases he : j=l
  · subst j; rw [Nat.choose_eq_zero_of_lt (by omega : l<l+1),Nat.choose_self]; simp; ring
  have hle : l+1≤j := by omega
  have hpow : j-l = j-(l+1)+1 := by omega
  have H : (j.choose (l+1):ℝ)*((l+1:ℕ):ℝ)=(j.choose l:ℝ)*((j:ℝ)-(l:ℝ)) := by
    have H0 := Nat.choose_succ_right_eq j l
    have H1 : ((j.choose (l+1)* (l+1):ℕ):ℝ)=((j.choose l*(j-l):ℕ):ℝ) := by exact_mod_cast H0
    push_cast [Nat.cast_sub (by omega : l≤j)] at H1
    simpa only [Nat.cast_add,Nat.cast_one] using H1
  rw [hpow,pow_succ]
  linear_combination ((r-1)*r^(j-(l+1))*r)*H

lemma diff_sum_forward (r : ℝ) (n l : ℕ) :
    ((l+1:ℕ):ℝ)*r*(B r n (l+2)-B r n (l+1)) =
      (r-1)^(l+1)*∑ j∈range n,(j.choose l:ℝ)*r^(j-l)*((r-1)*((j:ℝ)-(l:ℝ))-r*((l+1:ℕ):ℝ)) := by
  have H : ((l+1:ℕ):ℝ)*r*(B r n (l+2)-B r n (l+1)) =
    (r-1)^(l+1)*∑ j∈range n,((l+1:ℕ):ℝ)*r*((r-1)*(j.choose (l+1):ℝ)*r^(j-(l+1))-(j.choose l:ℝ)*r^(j-l)) := by
    have hsum : (∑ j∈range n,((l+1:ℕ):ℝ)*r*((r-1)*(j.choose (l+1):ℝ)*r^(j-(l+1))-(j.choose l:ℝ)*r^(j-l))) =
      ((l+1:ℕ):ℝ)*r*((r-1)*(∑ j∈range n,(j.choose (l+1):ℝ)*r^(j-(l+1)))-(∑ j∈range n,(j.choose l:ℝ)*r^(j-l))) := by
      rw [←mul_sum]
      simp_rw [mul_assoc (r-1)]
      rw [sum_sub_distrib,←mul_sum]
    rw [hsum,show l+2=l+1+1 by omega,B_succ,B_succ,pow_succ (r-1) (l+1)]
    ring
  rw [H]; congr 1; apply sum_congr rfl; intro j _; exact diff_term r j l

lemma diff_sum_reversed (r : ℝ) {n k : ℕ} (hk : 0<k) (hkn : k≤n) :
    (k:ℝ)*r*(B r n (k+1)-B r n k) =
      (r-1)^k*((((r-1)*(n:ℝ)-(2*r-1)*(k:ℝ)))*(∑ i∈range (n-k+1),revWeight r n k i)
        -(r-1)*(∑ i∈range (n-k+1),(i:ℝ)*revWeight r n k i)) := by
  obtain ⟨l,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk.ne'
  have H:=diff_sum_forward r n l
  change ((l+1:ℕ):ℝ)*r*(B r n (l+1+1)-B r n (l+1)) = _
  rw [show l+1+1=l+2 by omega,H]
  congr 1
  rw [←sum_range_reflect (fun j=>(j.choose l:ℝ)*r^(j-l)*((r-1)*((j:ℝ)-(l:ℝ))-r*((l+1:ℕ):ℝ))) n]
  have hsub : range (n-(l+1)+1)⊆range n := range_mono (by omega)
  rw [←sum_subset hsub]
  · calc
      _ = ∑ i∈range (n-(l+1)+1), revWeight r n (l+1) i * ((r-1)*(n:ℝ)-(2*r-1)*((l+1:ℕ):ℝ)-(r-1)*(i:ℝ)) := by
        apply sum_congr rfl; intro i hi
        have hi' := mem_range.mp hi
        have hcast : ((n-1-i:ℕ):ℝ)=(n:ℝ)-1-(i:ℝ) := by
          rw [Nat.cast_sub (by omega : i≤n-1),Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
        unfold revWeight
        have he : n-1-i-l=n-(l+1)-i := by omega
        rw [he,Nat.add_sub_cancel,hcast]
        push_cast
        ring
      _ = _ := by
        simp_rw [mul_sub,sum_sub_distrib,←sum_mul,mul_comm (revWeight r n (l+1) _),mul_assoc,←mul_sum]
        simp only [Nat.succ_eq_add_one]
        ring
  · intro i hi hn
    have hi' := mem_range.mp hi
    have hn' := not_lt.mp (fun h=>hn (mem_range.mpr h))
    rw [Nat.choose_eq_zero_of_lt (by omega : n-1-i<l),Nat.cast_zero,zero_mul,zero_mul]

-- Integral threshold: the difference is positive below it and strictly
-- negative otherwise. The strict bounds on the reversed finite weights
-- eliminate the possible integer-boundary ties.
theorem diff_pos_neg {r n k : ℕ} (hr : 2≤r) (hk : 0<k) (hkn : k<n) :
    ((2*r-1)*k<(r-1)*n→B (r:ℝ) n k<B (r:ℝ) n (k+1)) ∧
    ((r-1)*n≤(2*r-1)*k→B (r:ℝ) n (k+1)<B (r:ℝ) n k) := by
  have hr' : 1<(r:ℝ) := by exact_mod_cast (show 1<r by omega)
  have hp : 0<((r:ℝ)-1)^k := pow_pos (by linarith) _
  have hkr : 0<(k:ℝ)*(r:ℝ) := mul_pos (by exact_mod_cast hk) (by linarith)
  let W := ∑ i∈range (n-k+1),revWeight (r:ℝ) n k i
  let E := ∑ i∈range (n-k+1),(i:ℝ)*revWeight (r:ℝ) n k i
  obtain ⟨hW,hE,hbound⟩ := rev_sums (show 0<(r:ℝ) by linarith) hk hkn
  change 0<W at hW; change 0<E at hE; change ((r:ℝ)-1)*E<W at hbound
  have H := diff_sum_reversed (r:ℝ) hk hkn.le
  change (k:ℝ)*(r:ℝ)*(B (r:ℝ) n (k+1)-B (r:ℝ) n k) =
    ((r:ℝ)-1)^k*((((r:ℝ)-1)*(n:ℝ)-(2*(r:ℝ)-1)*(k:ℝ))*W-((r:ℝ)-1)*E) at H
  constructor
  · intro hh
    have hNat : (2*r-1)*k+1≤(r-1)*n := Nat.succ_le_of_lt hh
    have hc : (1:ℝ)≤((r:ℝ)-1)*(n:ℝ)-(2*(r:ℝ)-1)*(k:ℝ) := by
      have H' : (((2*r-1)*k+1:ℕ):ℝ)≤(((r-1)*n:ℕ):ℝ) := by exact_mod_cast hNat
      push_cast [Nat.cast_sub (by omega : 1≤2*r),Nat.cast_sub (by omega : 1≤r)] at H'
      linarith
    have hpos : 0<((((r:ℝ)-1)*(n:ℝ)-(2*(r:ℝ)-1)*(k:ℝ))*W-((r:ℝ)-1)*E) := by
      have hh := mul_le_mul_of_nonneg_right hc hW.le
      linarith
    have hd := mul_pos hp hpos
    rw [←H] at hd
    exact sub_pos.mp (pos_of_mul_pos_right hd hkr.le)
  · intro hh
    have hc : ((r:ℝ)-1)*(n:ℝ)-(2*(r:ℝ)-1)*(k:ℝ)≤0 := by
      have H' : (((r-1)*n:ℕ):ℝ)≤(((2*r-1)*k:ℕ):ℝ) := by exact_mod_cast hh
      push_cast [Nat.cast_sub (by omega : 1≤2*r),Nat.cast_sub (by omega : 1≤r)] at H'
      linarith
    have hneg : ((((r:ℝ)-1)*(n:ℝ)-(2*(r:ℝ)-1)*(k:ℝ))*W-((r:ℝ)-1)*E)<0 :=
      sub_neg.mpr ((mul_nonpos_of_nonpos_of_nonneg hc hW.le).trans_lt (mul_pos (by linarith) hE))
    have hd := mul_neg_of_pos_of_neg hp hneg
    rw [←H] at hd
    exact sub_neg.mp (neg_of_mul_neg_right hd hkr.le)

end Readdy
