import Chain
noncomputable section
open Finset Set Function
open scoped BigOperators Classical
namespace DS
variable {α : Type*} [Fintype α] [PartialOrder α]

def FullPred (α : Type*) [Fintype α] [PartialOrder α] : Prop :=
  ∀ b∈rest α,pred b=mins α

theorem wt_pos (b : α) : 0<wt b := by unfold wt; positivity
theorem wt_ge_one (b : α) : 1≤wt b := wt_pos b
theorem wt_of_full {b : α} (hb : pred b=mins α) : wt b=1 := by simp [wt,hb,t]
theorem wt_of_small {b : α} (h : (pred b).card<t α) : 2≤wt b := by
  unfold wt
  have hp : 1≤t α-(pred b).card := by omega
  exact (by norm_num : 2≤2^1).trans (pow_le_pow_right₀ (by decide : 1≤(2:ℕ)) hp)
theorem wt_sum_ge : r α≤∑ b∈rest α,wt b := by
  simpa [r] using (Finset.sum_le_sum (s:=rest α) (fun b _=>wt_ge_one b))
theorem wt_sum_extra {b : α} (hb : b∈rest α) (hs : (pred b).card<t α) :
    r α+1≤∑ x∈rest α,wt x := by
  have h := Finset.sum_le_sum (s:=(rest α).erase b) (fun x _=>wt_ge_one x)
  simp at h
  have he := Finset.sum_erase_add (rest α) wt hb
  have hc := Finset.card_erase_of_mem hb
  have hw := wt_of_small (b:=b) hs
  unfold r
  omega

theorem full_N (hc : ChainRest α) (hf : FullPred α) : countI α=2^t α+r α := by
  rw [chain_N hc]
  congr 1
  trans (∑ _b∈rest α,1)
  · apply Finset.sum_congr rfl
    intro b hb; exact wt_of_full (hf b hb)
  · simp [r]
theorem full_delta (hc : ChainRest α) (hf : FullPred α) {a : α} (ha : a∈mins α) :
    delta a=r α := by
  rw [chain_delta hc ha]
  trans (∑ _b∈rest α,(1:ℤ))
  · apply Finset.sum_congr rfl
    intro b hb
    rw [hf b hb,if_pos ha,wt_of_full (hf b hb)]; norm_num
  · simp [r]
theorem least_up (hc : ChainRest α) {b : α} (hb : b∈rest α)
    (hl : ∀ x∈rest α,b≤x) :
    up b=∑ x∈rest α,wt x := by
  rw [chain_up hc hb]
  exact Finset.sum_congr rfl (fun x hx=>if_pos (hl x hx))
theorem least_delta (hc : ChainRest α) {b : α} (hb : b∈rest α)
    (hl : ∀ x∈rest α,b≤x) :
    delta b=((∑ x∈rest α,wt x:ℕ):ℤ)-((2^t α:ℕ):ℤ) := by
  unfold delta
  rw [least_up hc hb hl,chain_N hc]
  push_cast
  ring
theorem second_up_full (hc : ChainRest α) (hf : FullPred α) {b c : α}
    (hb : b∈rest α) (hl : ∀ x∈rest α,b≤x)
    (hcm : c∈(rest α).erase b) (hcl : ∀ x∈(rest α).erase b,c≤x) :
    up c=r α-1 := by
  have hcb : c≠b := (Finset.mem_erase.mp hcm).1
  have hcq : c∈rest α := (Finset.mem_erase.mp hcm).2
  rw [chain_up hc hcq]
  have hnot : ¬c≤b := fun h=>hcb (le_antisymm h (hl c hcq))
  have he := Finset.sum_erase_add (rest α) (fun x=>if c≤x then wt x else 0) hb
  rw [if_neg hnot,add_zero] at he
  rw [←he]
  trans (∑ _x∈(rest α).erase b,1)
  · apply Finset.sum_congr rfl
    intro x hx
    rw [if_pos (hcl x hx),wt_of_full (hf x (Finset.mem_erase.mp hx).2)]
  · simp [Finset.card_erase_of_mem hb,r]
theorem second_delta_full (hc : ChainRest α) (hf : FullPred α) {b c : α}
    (hb : b∈rest α) (hl : ∀ x∈rest α,b≤x)
    (hcm : c∈(rest α).erase b) (hcl : ∀ x∈(rest α).erase b,c≤x)
    (hr : 2≤r α) :
    delta c=(r α:ℤ)-2-(2^t α:ℕ) := by
  unfold delta
  rw [second_up_full hc hf hb hl hcm hcl,full_N hc hf]
  rw [Nat.cast_sub (by omega : 1≤r α)]
  push_cast
  ring

theorem full_up_bound (hc : ChainRest α) (hf : FullPred α) {b : α} (hb : b∈rest α) :
    up b≤r α := by
  rw [chain_up hc hb]
  trans (∑ _x∈rest α,1)
  · apply Finset.sum_le_sum
    intro x hx
    rw [wt_of_full (hf x hx)]
    split <;> omega
  · simp [r]
theorem full_delta_bound (hc : ChainRest α) (hf : FullPred α) {b : α} (hb : b∈rest α) :
    delta b≤(r α:ℤ)-(2^t α:ℕ) := by
  unfold delta
  rw [full_N hc hf]
  have h := full_up_bound hc hf hb
  omega
theorem full_minScore (hc : ChainRest α) (hf : FullPred α) (q : ℝ) :
    minScore q α=(t α:ℝ)*q^(r α) := by
  unfold minScore
  trans ∑ _a∈mins α,q^(r α)
  · apply Finset.sum_congr rfl
    intro a ha; rw [full_delta hc hf ha,zpow_natCast]
  · simp [t,nsmul_eq_mul]
theorem full_score_upper (hc : ChainRest α) (hf : FullPred α) {q : ℝ} (hq : 1≤q) :
    score q α≤(t α:ℝ)*q^(r α)+(r α:ℝ)*q^((r α:ℤ)-(2^t α:ℕ)) := by
  rw [score_split,full_minScore hc hf]
  apply add_le_add_right
  trans (∑ _a∈rest α,q^((r α:ℤ)-(2^t α:ℕ)))
  · apply Finset.sum_le_sum
    intro a ha
    exact zpow_le_zpow_right₀ hq (full_delta_bound hc hf ha)
  · simp [r,nsmul_eq_mul]
end DS
