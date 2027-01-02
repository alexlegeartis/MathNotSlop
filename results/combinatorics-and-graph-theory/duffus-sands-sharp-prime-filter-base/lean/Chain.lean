import Counting
noncomputable section
open Finset Set Function
open scoped BigOperators Classical
namespace DS
variable {α : Type*} [Fintype α] [PartialOrder α]

def pred (b : α) : Finset α := req (rp b)
def wt (b : α) : ℕ := 2^(t α-(pred b).card)
theorem pred_sub (b : α) : pred b⊆mins α := req_sub _
theorem pred_nonempty {b : α} (hb : b∈rest α) : (pred b).Nonempty :=
  req_nonempty (rp_qideal b) (rp_nonempty hb)
theorem pred_le {a b : α} (hab : a≤b) : pred a⊆pred b := by
  intro x hx
  obtain ⟨hm,y,hy,hxy⟩ := mem_req.mp hx
  obtain ⟨hya,hyq⟩ := mem_rp.mp hy
  exact mem_req.mpr ⟨hm,y,mem_rp.mpr ⟨hya.trans hab,hyq⟩,hxy⟩
theorem pred_iff {a b : α} (hb : b∈rest α) :
    a∈pred b ↔ a∈mins α ∧ a<b := by
  constructor
  · intro hm
    obtain ⟨ha,x,hx,hax⟩ := mem_req.mp hm
    exact ⟨ha,hax.trans_le (mem_rp.mp hx).1⟩
  · rintro ⟨ha,hab⟩
    exact mem_req.mpr ⟨ha,b,mem_rp.mpr ⟨le_rfl,hb⟩,hab⟩

theorem delta_lift {a : α} (ha : a∈mins α) :
    delta a=∑ K∈qideals α, if a∈req K then (2^(t α-(req K).card):ℤ) else 0 := by
  calc
    _ = ∑ I∈ideals α,if hasAbove a I then (1:ℤ) else 0 := by rw [delta_card ha]; simp [excess]
    _ = ∑ K∈qideals α,∑ I∈lifts K,if hasAbove a I then (1:ℤ) else 0 := sum_fibers _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro K hK
      have hh (I : Finset α) (hI : I∈lifts K) : hasAbove a I ↔ a∈req K := by
        rw [←(Finset.mem_filter.mp hI).2,req_proj]
        simp [ha]
      calc
        _ = ∑ _I∈lifts K, if a∈req K then (1:ℤ) else 0 := by
          apply Finset.sum_congr rfl
          intro I hI
          by_cases H : a∈req K
          · simp [H, (hh I hI).mpr H]
          · have H' : ¬hasAbove a I := fun h=>H ((hh I hI).mp h)
            simp [H,H']
        _ = _ := by by_cases h : a∈req K <;> simp [h,lift_card hK]

theorem up_lift {b : α} (hb : b∈rest α) :
    up b=∑ K∈qideals α, if b∈K then 2^(t α-(req K).card) else 0 := by
  calc
    _ = ∑ I∈ideals α,if b∈I then (1:ℕ) else 0 := by simp [up]
    _ = ∑ K∈qideals α,∑ I∈lifts K,if b∈I then (1:ℕ) else 0 := sum_fibers _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro K hK
      have hh (I : Finset α) (hI : I∈lifts K) : b∈I ↔ b∈K := by
        rw [←(Finset.mem_filter.mp hI).2,Finset.mem_inter]; simp [hb]
      calc
        _ = ∑ _I∈lifts K, if b∈K then (1:ℕ) else 0 := by
          apply Finset.sum_congr rfl
          intro I hI
          by_cases H : b∈K
          · simp [H, (hh I hI).mpr H]
          · have H' : b∉I := fun h=>H ((hh I hI).mp h)
            simp [H,H']
        _ = _ := by by_cases h : b∈K <;> simp [h,lift_card hK]

theorem chain_qimage (hc : ChainRest α) : nqideals α=(rest α).image rp := by
  apply le_antisymm ?_ rp_set_sub
  intro K hK
  obtain ⟨hn,hq⟩ := mem_nqideals.mp hK
  have hsub := (mem_qideals.mp hq).1
  obtain ⟨x,hx,hmax⟩ := (K : Set α).toFinite.exists_maximal (by simpa using hn)
  have hx' : x∈K := by simpa using hx
  refine Finset.mem_image.mpr ⟨x,hsub hx',?_⟩
  ext y
  rw [mem_rp]
  constructor
  · rintro ⟨hy,hyr⟩
    exact (mem_qideals.mp hq).2 x hx' y hyr hy
  · intro hy
    refine ⟨?_,hsub hy⟩
    rcases hc y (hsub hy) x (hsub hx') with h|h
    · exact h
    · exact hmax (by simpa using hy) h

theorem chain_qideals (hc : ChainRest α) : qideals α=insert ∅ ((rest α).image rp) := by
  rw [←chain_qimage hc,nqideals,Finset.insert_erase qempty_mem]
theorem empty_not_rp : (∅ : Finset α)∉(rest α).image rp := by
  intro h; obtain ⟨b,hb,he⟩ := Finset.mem_image.mp h
  exact (rp_nonempty hb).ne_empty he
theorem chain_sum {β : Type*} [AddCommMonoid β] (hc : ChainRest α) (f : Finset α→β) :
    ∑ K∈qideals α,f K=f ∅+∑ b∈rest α,f (rp b) := by
  rw [chain_qideals hc,Finset.sum_insert empty_not_rp,Finset.sum_image]
  exact fun a ha b hb he=>rp_inj_on ha hb he

theorem chain_N (hc : ChainRest α) : countI α=2^t α+∑ b∈rest α,wt b := by
  rw [count_lifts,chain_sum hc,req_eq_empty,Finset.card_empty,Nat.sub_zero]
  rfl
theorem chain_delta (hc : ChainRest α) {a : α} (ha : a∈mins α) :
    delta a=∑ b∈rest α,if a∈pred b then (wt b:ℤ) else 0 := by
  rw [delta_lift ha,chain_sum hc,req_eq_empty]
  simp [pred,wt]
theorem chain_up (hc : ChainRest α) {a : α} (ha : a∈rest α) :
    up a=∑ b∈rest α,if a≤b then wt b else 0 := by
  rw [up_lift ha,chain_sum hc]
  simp [wt,pred,ha]

theorem least_rest (hc : ChainRest α) (hr : 0<r α) :
    ∃ b∈rest α,∀ x∈rest α,b≤x := by
  have hn : (rest α).Nonempty := Finset.card_pos.mp hr
  obtain ⟨b,hb,hmin⟩ := ((rest α : Finset α) : Set α).toFinite.exists_minimal (by simpa using hn)
  have hb' : b∈rest α := by simpa using hb
  refine ⟨b,hb',?_⟩
  intro x hx
  rcases hc b hb' x hx with h|h
  · exact h
  · exact hmin (by simpa using hx) h
theorem second_rest (hc : ChainRest α) {b : α} (hb : b∈rest α) (hr : 2≤r α) :
    ∃ c∈(rest α).erase b,∀ x∈(rest α).erase b,c≤x := by
  have hn : ((rest α).erase b).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hb]; unfold r at hr; omega)
  have hns : (((rest α).erase b : Finset α) : Set α).Nonempty := by obtain ⟨x,hx⟩ := hn; exact ⟨x,hx⟩
  obtain ⟨c,hc',hmin⟩ := (((rest α).erase b : Finset α) : Set α).toFinite.exists_minimal hns
  have hcm : c∈(rest α).erase b := hc'
  refine ⟨c,hcm,?_⟩
  intro x hx
  rcases hc c (Finset.mem_of_mem_erase hcm) x (Finset.mem_of_mem_erase hx) with h|h
  · exact h
  · exact hmin (show x∈(((rest α).erase b : Finset α) : Set α) from hx) h
end DS
