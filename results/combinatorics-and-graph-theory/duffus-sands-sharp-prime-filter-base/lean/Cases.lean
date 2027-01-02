import Shape
import Two
import Threshold
noncomputable section
open Finset Set Function
open scoped BigOperators Classical
namespace DS
variable {α : Type*} [Fintype α] [PartialOrder α]

theorem full_wt_sum (hf : FullPred α) : ∑ b∈rest α,wt b=r α := by
  trans (∑ _b∈rest α,1)
  · apply Finset.sum_congr rfl
    intro b hb; exact wt_of_full (hf b hb)
  · simp [r]
theorem least_delta_full (hc : ChainRest α) (hf : FullPred α) {b : α} (hb : b∈rest α)
    (hl : ∀ x∈rest α,b≤x) :
    delta b=(r α:ℤ)-(2^t α:ℕ) := by
  rw [least_delta hc hb hl,full_wt_sum hf]
theorem star_of_full (ht : t α=3) (hr : r α=1) (hf : FullPred α) : Star α := by
  refine ⟨ht,hr,?_⟩
  intro a ha b hb
  have H : a∈pred b := by rw [hf b hb]; exact ha
  exact ((pred_iff hb).mp H).2
theorem chain_if_small (h : r α≤1) : ChainRest α := by
  intro a ha b hb
  have he := Finset.card_le_one.mp h a ha b hb
  left; exact he.le
theorem star_chain (h : Star α) : ChainRest α := chain_if_small h.2.1.le
theorem star_full (h : Star α) : FullPred α := by
  intro b hb
  ext a
  rw [pred_iff hb]
  exact ⟨And.left,fun ha=>⟨ha,h.2.2 a ha b hb⟩⟩
theorem star_score {q : ℝ} (h : Star α) : score q α=starVal q := by
  have hc := star_chain h
  have hf := star_full h
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp h.2.1
  have hb' : b∈rest α := by rw [hb]; simp
  have hl : ∀ x∈rest α,b≤x := by intro x hx; rw [hb] at hx; simpa using (Finset.mem_singleton.mp hx).symm.le
  have hd := least_delta_full hc hf hb' hl
  rw [h.1,h.2.1] at hd
  norm_num at hd
  rw [score_split,full_minScore hc hf,hb,Finset.sum_singleton,hd,h.1,h.2.1]
  simp [starVal]
theorem star_card (h : Star α) : Fintype.card α=4 := by
  have H := parts_card (α:=α)
  have h1:=h.1
  have h2:=h.2.1
  omega

theorem two_full_strict (hc : ChainRest α) (hf : FullPred α) (ht : t α=2)
    (hr : 1≤r α) (hr' : r α≤5) :
    (Fintype.card α:ℝ)<score p0 α := by
  obtain ⟨b,hb,hl⟩ := least_rest hc (by omega)
  have he := least_delta_full hc hf hb hl
  rw [ht] at he
  norm_num at he
  have Hm := full_minScore hc hf p0
  rw [ht] at Hm
  push_cast at Hm
  have hcard : (Fintype.card α:ℝ)=(r α:ℝ)+2 := by
    exact_mod_cast (show Fintype.card α=r α+2 by have := parts_card (α:=α); omega)
  rw [hcard]
  by_cases h : r α=1
  · have H := score_one_lower (q:=p0) (by norm_num [p0]) hb
    rw [Hm,he,h] at H
    rw [h]
    norm_num at H ⊢
    exact two_full_scalar_one.trans_le H
  · have h2 : 2≤r α := by omega
    obtain ⟨c,hc',hcl⟩ := second_rest hc hb h2
    have H := score_two_lower (q:=p0) (by norm_num [p0]) hb (Finset.mem_erase.mp hc').2
      (Finset.mem_erase.mp hc').1.symm
    have he2 := second_delta_full hc hf hb hl hc' hcl h2
    rw [ht] at he2
    norm_num at he2
    rw [Hm,he,he2] at H
    have E : (r α:ℤ)-2-4=(r α:ℤ)-6 := by omega
    rw [E] at H
    exact (two_full_scalar h2 hr').trans_le H

theorem two_chain_strict (hc : ChainRest α) (ht : t α=2)
    (hr : 1≤r α) (hr' : r α≤5) :
    (Fintype.card α:ℝ)<score p0 α := by
  by_cases hf : FullPred α
  · exact two_full_strict hc hf ht hr hr'
  · unfold FullPred at hf
    push_neg at hf
    obtain ⟨b,hb,hn⟩ := hf
    have hsmall : (pred b).card<t α := by
      apply lt_of_le_of_ne (Finset.card_le_card (pred_sub b))
      intro eq; exact hn (Finset.eq_of_subset_of_card_le (pred_sub b) eq.ge)
    have H := (two_small_scalar hr hr').trans_le (two_small_score hc ht hb hsmall)
    have hcard : (Fintype.card α:ℝ)=(r α:ℝ)+2 := by
      exact_mod_cast (show Fintype.card α=r α+2 by have := parts_card (α:=α); omega)
    rwa [hcard]

theorem three_small_charge (hc : ChainRest α) (ht : t α=3) {b : α}
    (hb : b∈rest α) (hs : (pred b).card<t α) :
    (3:ℤ)*(r α:ℤ)+1≤∑ a∈mins α,delta a := by
  rw [surplus_lifts,chain_sum hc,req_eq_empty,Finset.card_empty,Nat.cast_zero,zero_mul,zero_add]
  let f := fun x : α=>((pred x).card:ℤ)*2^(t α-(pred x).card)
  change 3*(r α:ℤ)+1≤∑ x∈rest α,f x
  have hterm (x : α) (hx : x∈rest α) : (3:ℤ)≤f x := by
    have H := term_charge (mem_nqideals.mpr ⟨rp_nonempty hx,rp_qideal x⟩)
    change (t α:ℤ)≤f x at H
    simpa [ht] using H
  have hpos := Finset.card_pos.mpr (pred_nonempty hb)
  have hcard : (pred b).card=1 ∨ (pred b).card=2 := by omega
  have he : f b=4 := by rcases hcard with he|he <;> norm_num [f,he,ht]
  have H := Finset.sum_le_sum (s:=(rest α).erase b)
    (fun x hx=>hterm x (Finset.mem_erase.mp hx).2)
  have hc' := Finset.sum_erase_add (rest α) f hb
  have hcn := Finset.card_erase_of_mem hb
  have hr : 1≤r α := Finset.card_pos.mpr ⟨b,hb⟩
  simp only [Finset.sum_const,nsmul_eq_mul] at H
  rw [hcn,show (rest α).card=r α from rfl,Nat.cast_sub hr] at H
  rw [he] at hc'
  omega

theorem three_small_strict (hc : ChainRest α) (ht : t α=3) (hr : 1≤r α)
    (hr' : r α≤2) (hf : ¬FullPred α) :
    (Fintype.card α:ℝ)<score p0 α := by
  unfold FullPred at hf
  push_neg at hf
  obtain ⟨b,hb,hn⟩ := hf
  have hs : (pred b).card<t α := by
    apply lt_of_le_of_ne (Finset.card_le_card (pred_sub b))
    intro eq; exact hn (Finset.eq_of_subset_of_card_le (pred_sub b) eq.ge)
  have h := three_small_charge hc ht hb hs
  have H := min_support (α:=α) (q:=p0) (by norm_num [p0]) (r α) (e:=1) (by simpa [ht] using h)
  rw [ht] at H
  push_cast at H
  have H' : 2*p0^(r α)+p0^(r α+1)≤minScore p0 α := by rw [pow_succ]; linarith
  have H'' := (three_small_scalar hr hr').trans_le H'
  have hc' : (r α:ℝ)+3=Fintype.card α := by exact_mod_cast (show r α+3=Fintype.card α by have := parts_card (α:=α); omega)
  rw [hc'] at H''
  exact H''.trans (score_gt_min (by norm_num [p0]) (by omega))

theorem three_full_two_strict (hc : ChainRest α) (hf : FullPred α) (ht : t α=3) (hr : r α=2) :
    (Fintype.card α:ℝ)<score p0 α := by
  obtain ⟨b,hb,hl⟩ := least_rest hc (by omega)
  obtain ⟨c,hc',hcl⟩ := second_rest hc hb (by omega)
  have h1 := least_delta_full hc hf hb hl
  have h2 := second_delta_full hc hf hb hl hc' hcl (by omega)
  have H := score_two_lower (q:=p0) (by norm_num [p0]) hb (Finset.mem_erase.mp hc').2 (Finset.mem_erase.mp hc').1.symm
  rw [full_minScore hc hf,ht,hr] at H
  rw [ht,hr] at h1 h2
  norm_num at h1 h2
  rw [h1,h2] at H
  have hc' : Fintype.card α=5 := by have := parts_card (α:=α); omega
  rw [hc']
  norm_num at H ⊢
  exact three_full_scalar.trans_le H

end DS
