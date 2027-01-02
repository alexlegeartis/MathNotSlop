import Shape
import MinBound
noncomputable section
open Finset Set Function
open scoped BigOperators Classical
namespace DS
variable {α : Type*} [Fintype α] [PartialOrder α]

theorem two_charge_sum (hc : ChainRest α) (ht : t α=2) :
    ∑ a∈mins α,delta a=2*(r α:ℤ) := by
  rw [surplus_lifts,chain_sum hc,req_eq_empty,Finset.card_empty,Nat.cast_zero,zero_mul,zero_add]
  trans (∑ _b∈rest α,(2:ℤ))
  · apply Finset.sum_congr rfl
    intro b hb
    have hm := Finset.card_pos.mpr (pred_nonempty hb)
    have hle : (pred b).card≤2 := by rw [←ht]; exact Finset.card_le_card (pred_sub b)
    have he : (pred b).card=1 ∨ (pred b).card=2 := by omega
    change ((pred b).card:ℤ)*2^(t α-(pred b).card)=2
    rcases he with he|he <;> norm_num [ht,he]
  · simp [r,nsmul_eq_mul,mul_comm]

theorem two_exists_common (hc : ChainRest α) (ht : t α=2) {b : α}
    (hb : b∈rest α) (hsmall : (pred b).card<t α) :
    ∃ a∈mins α,∀ x∈rest α,a∈pred x := by
  obtain ⟨a,ha⟩ := pred_nonempty hb
  have hcard : (pred b).card=1 := by
    have hpos := Finset.card_pos.mpr (pred_nonempty hb)
    omega
  have hsingle : pred b={a} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr ha)
    simp [hcard]
  refine ⟨a,pred_sub b ha,?_⟩
  intro x hx
  rcases hc b hb x hx with h|h
  · exact pred_le h ha
  · have hs : pred x⊆{a} := hsingle ▸ pred_le h
    obtain ⟨y,hy⟩ := pred_nonempty hx
    have he := Finset.mem_singleton.mp (hs hy)
    exact he ▸ hy

theorem two_small_min (hc : ChainRest α) (ht : t α=2) {b : α}
    (hb : b∈rest α) (hsmall : (pred b).card<t α) :
    p0^((r α:ℤ)+1)+p0^((r α:ℤ)-1)≤minScore p0 α := by
  obtain ⟨a,ha,hall⟩ := two_exists_common hc ht hb hsmall
  have hcard : (mins α).card=2 := ht
  obtain ⟨x,y,hxy,he⟩ := Finset.card_eq_two.mp hcard
  have haa : a=x ∨ a=y := by simpa [he] using ha
  let c := if a=x then y else x
  have hne : a≠c := by
    rcases haa with hx|hy
    · simp [c,hx,hxy]
    · have hnx : a≠x := by simpa [hy] using hxy.symm
      change a ≠ if a=x then y else x
      rw [if_neg hnx]
      exact hnx
  have he' : mins α={a,c} := by
    rcases haa with hx|hy
    · simp [he,c,hx]
    · have hnx : a≠x := by simpa [hy] using hxy.symm
      have hcx : c=x := if_neg hnx
      rw [he,hcx,hy]
      exact Finset.pair_comm x y
  have hda : delta a=(∑ x∈rest α,wt x:ℕ) := by
    rw [chain_delta hc ha,Nat.cast_sum]
    exact Finset.sum_congr rfl (fun x hx=>if_pos (hall x hx))
  have hda' : (r α:ℤ)+1≤delta a := by
    rw [hda]
    exact_mod_cast wt_sum_extra hb hsmall
  have hsum := two_charge_sum hc ht
  rw [he',Finset.sum_insert (by simpa using hne),Finset.sum_singleton] at hsum
  change _≤∑ i∈mins α,p0^(delta i)
  rw [he',Finset.sum_insert (by simpa using hne),Finset.sum_singleton]
  have hp : 1≤p0 := by norm_num [p0]
  have h1 := support_z hp (delta a) ((r α:ℤ)+1)
  have h2 := support_z hp (delta c) ((r α:ℤ)-1)
  have h3 : p0^((r α:ℤ)-1)≤p0^((r α:ℤ)+1) := zpow_le_zpow_right₀ hp (by omega)
  have H : (delta a:ℝ)+(delta c:ℝ)=2*(r α:ℝ) := by exact_mod_cast hsum
  have H' : (r α:ℝ)+1≤delta a := by exact_mod_cast hda'
  have hpos : 0≤p0-1 := by linarith
  push_cast at h1 h2
  have hdev : (delta c:ℝ)-((r α:ℝ)-1)=-((delta a:ℝ)-((r α:ℝ)+1)) := by linarith
  rw [hdev] at h2
  nlinarith only [h1,h2,mul_nonneg (mul_nonneg (sub_nonneg.mpr H') hpos) (sub_nonneg.mpr h3)]

theorem two_small_score (hc : ChainRest α) (ht : t α=2) {b : α}
    (hb : b∈rest α) (hsmall : (pred b).card<t α) :
    p0^((r α:ℤ)+1)+p0^((r α:ℤ)-1)+p0^((r α:ℤ)-3)≤score p0 α := by
  have hr : 0<r α := Finset.card_pos.mpr ⟨b,hb⟩
  obtain ⟨c,hc',hl⟩ := least_rest hc hr
  have h := least_delta hc hc' hl
  have hw := wt_sum_extra hb hsmall
  rw [ht] at h
  norm_num at h
  have hw' : (r α:ℤ)+1≤ ∑ x∈rest α,(wt x:ℤ) := by exact_mod_cast hw
  have h' : (r α:ℤ)-3≤delta c := by omega
  have hp : 1≤p0 := by norm_num [p0]
  exact (add_le_add (two_small_min hc ht hb hsmall) (zpow_le_zpow_right₀ hp h')).trans (score_one_lower (by norm_num [p0]) hc')
end DS
