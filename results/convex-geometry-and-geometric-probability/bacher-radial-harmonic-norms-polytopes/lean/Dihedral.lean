import Homometry
open scoped BigOperators
open Set Function
namespace Bacher
noncomputable section

theorem digit_five_true : ∃x,digit true x=5 := by decide
theorem digit_five_false : ∀x,digit false x≠5 := by decide

theorem digit_missing_for_flip (b c : Bool) (h : b≠c) : ∃x,∀y,digit b x≠digit c y := by
  cases b <;> cases c
  · contradiction
  · obtain ⟨x,hx⟩ := digit_seven_false
    exact ⟨x,fun y hxy=>digit_seven_true y (hxy ▸ hx)⟩
  · obtain ⟨x,hx⟩ := digit_five_true
    exact ⟨x,fun y hxy=>digit_five_false y (hxy ▸ hx)⟩
  · contradiction

theorem E_subset_mask {k : ℕ} (b c : Mask k) (h : E b⊆E c) : b=c := by
  funext i
  by_contra hn
  obtain ⟨xi,hxi⟩ := digit_missing_for_flip (b i) (c i) hn
  choose z hz using (fun j : Fin k=>digit_zero (b j))
  let x := Function.update z i xi
  have hx : (code b x:ℤ)∈E b := ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := h hx
  have hcode : code b x=code c y := by exact_mod_cast hy.symm
  have hd := enc_injective_bounded (f:=fun j=>digit (b j) (x j)) (g:=fun j=>digit (c j) (y j))
    (fun j=>(digit_le _ _).trans_lt (by decide)) (fun j=>(digit_le _ _).trans_lt (by decide)) hcode
  have hi := congrFun hd i
  simp [x] at hi
  exact hxi (y i) hi

/-- The gap argument is equivalent to a short endpoint argument: a cyclic
translation sending the small half-interval into itself must send 0
and its maximum there, forcing zero offset. -/
theorem E_translation {k : ℕ} (b c : Mask k) (t : ℤ)
    (h : ∀n∈E b,(n+t)%(N0 k:ℤ)∈E c) : b=c := by
  let r := t%(N0 k:ℤ)
  have hr : r∈E c := by simpa [r] using h 0 (E_zero b)
  obtain ⟨hr0,hrM⟩ := E_bound c hr
  have hM : ((maxEnc k:ℤ)+r)%(N0 k:ℤ)∈E c := by
    have H := h (maxEnc k) (E_top b)
    rw [Int.add_emod] at H ⊢
    simpa [r,Int.emod_emod] using H
  have hj : (maxEnc k:ℤ)+r<N0 k := by unfold N0; push_cast; omega
  rw [Int.emod_eq_of_lt (by omega) hj] at hM
  have hR := (E_bound c hM).2
  have hrz : r=0 := by omega
  apply E_subset_mask b c
  intro n hn
  have H := h n hn
  obtain ⟨hn0,hnM⟩ := E_bound b hn
  have hlt : n<N0 k := by unfold N0; push_cast; omega
  rw [Int.add_emod,Int.emod_eq_of_lt hn0 hlt,show t%(N0 k:ℤ)=0 from hrz,add_zero,Int.emod_eq_of_lt hn0 hlt] at H
  exact H

/-- Reflections must have offset M; they send the common element M−2 to
2, which is absent from every digit set. -/
theorem E_no_reflection {k : ℕ} (b c : Mask (k+1)) (t : ℤ)
    (h : ∀n∈E b,(t-n)%(N0 (k+1):ℤ)∈E c) : False := by
  let M : ℤ := maxEnc (k+1)
  let L : ℤ := N0 (k+1)
  have hL : L=2*M+1 := by simp [L,N0,M]
  have hM : 15≤M := by simp [M,maxEnc]
  let r := t%L
  have hr : r∈E c := by simpa [r,L] using h 0 (E_zero b)
  obtain ⟨hr0,hrM⟩ := E_bound c hr
  change r≤M at hrM
  have hEnd : (r-M)%L∈E c := by
    have H := h M (E_top b)
    change (t-M)%L∈E c at H
    rw [Int.sub_emod] at H ⊢
    simpa [r,Int.emod_emod] using H
  have hre : r=M := by
    by_contra hn
    have hlo : 0≤r-M+L := by omega
    have hhi : r-M+L<L := by omega
    have he : (r-M)%L=r-M+L := by
      calc
        _=((r-M)+L)%L := by rw [Int.add_emod,Int.emod_self,add_zero,Int.emod_emod]
        _=_ := Int.emod_eq_of_lt hlo hhi
    rw [he] at hEnd
    have hbd := (E_bound c hEnd).2
    change r-M+L≤M at hbd
    omega
  have H := h (M-2) (E_top_minus_two b)
  change (t-(M-2))%L∈E c at H
  have hM2 : 0≤M-2 ∧ M-2<L := by omega
  rw [Int.sub_emod,show t%L=M from hre,Int.emod_eq_of_lt hM2.1 hM2.2,show M-(M-2)=2 by ring,Int.emod_eq_of_lt (by norm_num : (0:ℤ)≤2) (by omega : (2:ℤ)<L)] at H
  exact E_no_two c H

theorem N0_dvd_N (k : ℕ) : (N0 k:ℤ)∣(N k:ℤ) := by
  refine ⟨2,?_⟩; simp [N]; ring

theorem F_translation {k : ℕ} (b c : Mask k) (t : ℤ)
    (h : ∀n∈F b,(n+t)%(N k:ℤ)∈F c) : b=c := by
  apply E_translation b c t
  intro n hn
  have H := F_mod_E c (h n (E_subset_F b hn))
  rwa [Int.emod_emod_of_dvd _ (N0_dvd_N k)] at H

theorem F_no_reflection {k : ℕ} (b c : Mask (k+1)) (t : ℤ)
    (h : ∀n∈F b,(t-n)%(N (k+1):ℤ)∈F c) : False := by
  apply E_no_reflection b c t
  intro n hn
  have H := F_mod_E c (h n (E_subset_F b hn))
  rwa [Int.emod_emod_of_dvd _ (N0_dvd_N (k+1))] at H
end
end Bacher
