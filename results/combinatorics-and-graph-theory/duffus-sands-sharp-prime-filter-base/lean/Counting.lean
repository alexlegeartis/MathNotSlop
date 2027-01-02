import Lift
noncomputable section
open Finset Set Function
open scoped BigOperators Classical
namespace DS
variable {α : Type*} [Fintype α] [PartialOrder α]

def rp (a : α) : Finset α := principal a∩rest α
@[simp] theorem mem_rp {a b : α} : b∈rp a ↔ b≤a ∧ b∈rest α := by simp [rp]
theorem rp_qideal (a : α) : rp a∈qideals α := proj_qideal (principal_ideal a)
theorem rp_inj_on {a b : α} (ha : a∈rest α) (hb : b∈rest α) (h : rp a=rp b) : a=b := by
  apply le_antisymm
  · have H : a∈rp a := mem_rp.mpr ⟨le_rfl,ha⟩
    rw [h] at H; exact (mem_rp.mp H).1
  · have H : b∈rp b := mem_rp.mpr ⟨le_rfl,hb⟩
    rw [←h] at H; exact (mem_rp.mp H).1
theorem rp_nonempty {a : α} (ha : a∈rest α) : (rp a).Nonempty :=
  ⟨a,mem_rp.mpr ⟨le_rfl,ha⟩⟩
theorem qempty_mem : (∅ : Finset α)∈qideals α := by simp [mem_qideals,DownQ]
def nqideals (α : Type*) [Fintype α] [PartialOrder α] : Finset (Finset α) := (qideals α).erase ∅
theorem mem_nqideals {K : Finset α} : K∈nqideals α ↔ K.Nonempty ∧ K∈qideals α := by
  simp [nqideals,Finset.nonempty_iff_ne_empty]
theorem rp_set_sub : (rest α).image rp⊆nqideals α := by
  intro K hK
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hK
  exact mem_nqideals.mpr ⟨rp_nonempty ha,rp_qideal a⟩
theorem qcard_ge : r α≤(nqideals α).card := by
  have hc : ((rest α).image rp).card=r α :=
    Finset.card_image_of_injOn (fun a ha b hb he=>rp_inj_on ha hb he)
  rw [←hc]
  exact Finset.card_le_card rp_set_sub
theorem qcard_extra (h : ¬ChainRest α) : r α+1≤(nqideals α).card := by
  unfold ChainRest at h
  push_neg at h
  obtain ⟨a,ha,b,hb,hab,hba⟩ := h
  let K := rp a∪rp b
  have hk : K∈qideals α := by
    refine mem_qideals.mpr ⟨?_,?_⟩
    · exact Finset.union_subset (mem_qideals.mp (rp_qideal a)).1 (mem_qideals.mp (rp_qideal b)).1
    · intro x hx y hy hyx
      rcases Finset.mem_union.mp hx with hx|hx
      · exact Finset.mem_union_left _ ((mem_qideals.mp (rp_qideal a)).2 x hx y hy hyx)
      · exact Finset.mem_union_right _ ((mem_qideals.mp (rp_qideal b)).2 x hx y hy hyx)
  have hKne : K.Nonempty := ⟨a,Finset.mem_union_left _ (mem_rp.mpr ⟨le_rfl,ha⟩)⟩
  have hnot : K∉(rest α).image rp := by
    intro hm
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hm
    have Hza : z∈K := he ▸ mem_rp.mpr ⟨le_rfl,hz⟩
    have H1 : a≤z := (mem_rp.mp (he.symm ▸ Finset.mem_union_left (rp b) (mem_rp.mpr ⟨le_rfl,ha⟩))).1
    have H2 : b≤z := (mem_rp.mp (he.symm ▸ Finset.mem_union_right (rp a) (mem_rp.mpr ⟨le_rfl,hb⟩))).1
    rcases Finset.mem_union.mp Hza with hz|hz
    · exact hba (H2.trans (mem_rp.mp hz).1)
    · exact hab (H1.trans (mem_rp.mp hz).1)
  have hsub : insert K ((rest α).image rp)⊆nqideals α := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact mem_nqideals.mpr ⟨hKne,hk⟩
    · exact rp_set_sub hx
  have hc : ((rest α).image rp).card=r α :=
    Finset.card_image_of_injOn (fun a ha b hb he=>rp_inj_on ha hb he)
  have hh := Finset.card_le_card hsub
  rwa [Finset.card_insert_of_notMem hnot,hc] at hh

theorem two_pow_ge (n : ℕ) : n+1≤2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega
theorem charge_bound {m t : ℕ} (hm : 0<m) (hmt : m≤t) : t≤m*2^(t-m) := by
  have h1 := Nat.mul_le_mul_left m (two_pow_ge (t-m))
  have h2 := Nat.mul_le_mul_right (t-m) (show 1≤m by omega)
  rw [one_mul] at h2
  rw [Nat.mul_add,mul_one] at h1
  omega
theorem term_charge {K : Finset α} (hK : K∈nqideals α) :
    (t α:ℤ)≤((req K).card:ℤ)*2^(t α-(req K).card) := by
  obtain ⟨hn,hQ⟩ := mem_nqideals.mp hK
  have hm := Finset.card_pos.mpr (req_nonempty hQ hn)
  have hmt := Finset.card_le_card (req_sub K)
  exact_mod_cast charge_bound hm hmt
theorem surplus_ge_qcard :
    (t α:ℤ)*((nqideals α).card:ℤ)≤∑ a∈mins α,delta a := by
  rw [surplus_lifts]
  have h := Finset.sum_le_sum (s:=nqideals α) (fun K hK=>term_charge hK)
  simp only [Finset.sum_const,nsmul_eq_mul] at h
  have hzero : (∑ K∈nqideals α,((req K).card:ℤ)*2^(t α-(req K).card)) =
      ∑ K∈qideals α,((req K).card:ℤ)*2^(t α-(req K).card) := by
    unfold nqideals
    rw [←Finset.sum_erase_add _ _ qempty_mem,req_eq_empty,Finset.card_empty,Nat.cast_zero,zero_mul,add_zero]
  rw [hzero] at h
  simpa [mul_comm] using h
theorem surplus_ge : (t α:ℤ)*(r α:ℤ)≤∑ a∈mins α,delta a := by
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast qcard_ge (α:=α)) (by positivity)).trans surplus_ge_qcard
theorem surplus_extra (h : ¬ChainRest α) :
    (t α:ℤ)*((r α:ℤ)+1)≤∑ a∈mins α,delta a := by
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast qcard_extra h) (by positivity)).trans surplus_ge_qcard
end DS
