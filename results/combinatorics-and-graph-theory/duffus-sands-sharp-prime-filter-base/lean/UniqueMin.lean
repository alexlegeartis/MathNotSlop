import QBridge
import Chain
import Scalar
noncomputable section
open Finset Set Function
open scoped BigOperators Classical
namespace DS
variable {α : Type*} [Fintype α] [PartialOrder α]

theorem unique_req {K : Finset α} (ht : t α=1) (hK : K∈nqideals α) :
    req K=mins α := by
  obtain ⟨hn,hq⟩ := mem_nqideals.mp hK
  have hp := Finset.card_pos.mpr (req_nonempty hq hn)
  apply Finset.eq_of_subset_of_card_le (req_sub K)
  change t α≤(req K).card
  omega
theorem unique_weight (ht : t α=1) {K : Finset α} (hK : K∈nqideals α) :
    2^(t α-(req K).card)=1 := by rw [unique_req ht hK]; simp [t]
theorem unique_N (ht : t α=1) : countI α=countI (Rem α)+1 := by
  rw [countI_Q,count_lifts]
  have h := Finset.sum_erase_add (qideals α) (fun K=>2^(t α-(req K).card)) qempty_mem
  rw [←h,req_eq_empty,Finset.card_empty,Nat.sub_zero,ht]
  have H : (∑ K∈(qideals α).erase ∅,2^(1-(req K).card))=((qideals α).erase ∅).card := by
    trans (∑ _K∈(qideals α).erase ∅,1)
    · apply Finset.sum_congr rfl
      intro K hK
      simpa [ht] using unique_weight ht (show K∈nqideals α from hK)
    · simp
  rw [H,Finset.card_erase_of_mem qempty_mem]
  have hp := Finset.card_pos.mpr ⟨(∅:Finset α),qempty_mem (α:=α)⟩
  omega
theorem unique_up (ht : t α=1) (b : Rem α) : up b.val=up b := by
  rw [up_Q,up_lift b.property]
  trans (∑ K∈qideals α, if b.val∈K then 1 else 0)
  · apply Finset.sum_congr rfl
    intro K hK
    by_cases h : b.val∈K
    · have hKn : K.Nonempty := ⟨b.val,h⟩
      rw [if_pos h,if_pos h,unique_weight ht (mem_nqideals.mpr ⟨hKn,hK⟩)]
    · simp [h]
  · simp
theorem unique_delta_rest (ht : t α=1) (b : Rem α) : delta b.val=delta b-1 := by
  unfold delta
  rw [unique_up ht b,unique_N ht]
  push_cast
  ring
theorem unique_delta_min (ht : t α=1) {a : α} (ha : a∈mins α) :
    delta a=(countI α:ℤ)-2 := by
  rw [delta_lift ha,unique_N ht,countI_Q]
  have h := Finset.sum_erase_add (qideals α) (fun K=>if a∈req K then (2^(t α-(req K).card):ℤ) else 0) qempty_mem
  rw [←h,req_eq_empty,if_neg (Finset.notMem_empty _),add_zero]
  have H : (∑ K∈(qideals α).erase ∅,if a∈req K then (2^(t α-(req K).card):ℤ) else 0)=((qideals α).erase ∅).card := by
    trans (∑ _K∈(qideals α).erase ∅,(1:ℤ))
    · apply Finset.sum_congr rfl
      intro K hK
      have hk := unique_req ht (show K∈nqideals α from hK)
      rw [hk,if_pos ha]
      rw [show (mins α).card=t α from rfl,Nat.sub_self,pow_zero]
    · simp
  rw [H,Finset.card_erase_of_mem qempty_mem]
  have hp := Finset.card_pos.mpr ⟨(∅:Finset α),qempty_mem (α:=α)⟩
  omega

theorem rem_card : Fintype.card (Rem α)=r α := Fintype.card_coe (rest α)
theorem rest_sum_rem {β : Type*} [AddCommMonoid β] (f : α→β) :
    ∑ a∈rest α,f a=∑ b : Rem α,f b.val := by
  classical
  symm
  refine Finset.sum_bij (fun b _=>b.val) ?_ ?_ ?_ ?_
  · intro b hb; exact b.property
  · intro b hb c hc he; exact Subtype.ext he
  · intro x hx; exact ⟨⟨x,hx⟩,Finset.mem_univ _,rfl⟩
  · intro b hb; rfl

theorem unique_min_step {q : ℝ} (hq : 1<q) (ht : t α=1) (hr : 0<r α)
    (ih : (Fintype.card (Rem α):ℝ)≤score q (Rem α)) :
    (Fintype.card α:ℝ)<score q α := by
  have hq0 : 0<q := by linarith
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp ht
  have ham : a∈mins α := by rw [ha]; simp
  rw [score_split]
  have hm : minScore q α=q^((countI α:ℤ)-2) := by
    unfold minScore; rw [ha,Finset.sum_singleton,unique_delta_min ht ham]
  rw [hm,rest_sum_rem]
  have he : (∑ b : Rem α,q^(delta b.val))=score q (Rem α)*q⁻¹ := by
    simp_rw [unique_delta_rest ht,zpow_sub₀ hq0.ne',zpow_one,div_eq_mul_inv]
    rw [←Finset.sum_mul]; rfl
  rw [rem_card] at ih
  rw [he]
  have hparts := parts_card (α:=α)
  have hc : (r α:ℤ)≤(countI α:ℤ)-2 := by have H := count_ge (α:=α); omega
  have hpow := zpow_le_zpow_right₀ hq.le hc
  rw [zpow_natCast] at hpow
  have hb := one_add_mul_sub_le_pow (by linarith : -1≤q) (r α)
  have hi := mul_le_mul_of_nonneg_right ih (inv_nonneg.mpr hq0.le)
  have hh : 1<q+q⁻¹-1 := by
    apply (lt_of_mul_lt_mul_right ?_ hq0.le)
    rw [sub_mul,add_mul,inv_mul_cancel₀ hq0.ne',one_mul]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hq)]
  have hr' : 0<(r α:ℝ) := by exact_mod_cast hr
  have hs := mul_pos hr' (sub_pos.mpr hh)
  have hcard : (Fintype.card α:ℝ)=1+(r α:ℝ) := by exact_mod_cast (show Fintype.card α=1+r α by omega)
  rw [hcard]
  nlinarith
end DS
