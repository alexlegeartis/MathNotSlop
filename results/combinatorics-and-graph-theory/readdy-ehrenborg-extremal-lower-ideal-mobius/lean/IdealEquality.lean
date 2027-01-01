import Weighted

noncomputable section
open Finset
open scoped BigOperators
namespace Readdy
attribute [local instance] Classical.propDecidable
variable {P : Type*} [Fintype P] [PartialOrder P] [OrderBot P] [OrderTop P]

lemma profile_one_full {g : RankData P} {w : P→ℝ} (hw : ∀ x,0<w x)
    {I : Finset P} {i : ℕ} (hW : 0<total g w i) (hp : profile g w I i=1) : rankSet g i⊆I := by
  have he : mass g w I i=total g w i := by
    have H := (div_eq_iff hW.ne').mp hp; simpa using H
  intro x hx
  by_contra hn
  have hsub : I.filter (fun y=>g.ρ y=i)⊆rankSet g i := by
    intro y hy; exact (mem_rankSet g i y).mpr (mem_filter.mp hy).2
  have hnot : x∉I.filter (fun y=>g.ρ y=i) := fun h=>hn (mem_filter.mp h).1
  have H := sum_lt_sum_of_subset hsub hx hnot (hw x) (fun y _ _=>(hw y).le)
  change mass g w I i<total g w i at H
  exact H.ne he
lemma profile_zero_empty {g : RankData P} {w : P→ℝ} (hw : ∀ x,0<w x)
    {I : Finset P} {i : ℕ} (hW : 0<total g w i) (hp : profile g w I i=0) {x : P} (hx : x∈rankSet g i) : x∉I := by
  have he : mass g w I i=0 := by
    have H := (div_eq_iff hW.ne').mp hp; simpa using H
  intro hxi
  have H : x∈I.filter (fun y=>g.ρ y=i) := mem_filter.mpr ⟨hxi,(mem_rankSet g i x).mp hx⟩
  have hpos : w x≤mass g w I i := single_le_sum (fun y _=>(hw y).le) H
  exact (not_lt_of_ge (he ▸ hpos)) (hw x)
lemma ideal_of_profile_step {g : RankData P} {w : P→ℝ} (hw : ∀ x,0<w x) (hW : ∀ i≤g.R,0<total g w i)
    {I : Finset P} {k : ℕ} (h : ∀ i≤g.R,profile g w I i=if i≤k then 1 else 0) : I=prefixIdeal g k := by
  ext x
  rw [mem_prefix]
  have hρ := rank_le g x
  have H := h (g.ρ x) hρ
  constructor
  · intro hx
    by_contra hn
    rw [if_neg hn] at H
    exact (profile_zero_empty hw (hW _ hρ) H ((mem_rankSet g (g.ρ x) x).mpr rfl)) hx
  · intro hx
    rw [if_pos hx] at H
    exact profile_one_full hw (hW _ hρ) H ((mem_rankSet g (g.ρ x) x).mpr rfl)

-- If each sign has at most one extremizing prefix, every maximizing ideal
-- is a prefix for strictly positive weights. Opposite-sign ties are allowed.
theorem ideal_prefix_from_unique_sign {g : RankData P} {w : P→ℝ} (hw : ∀ x,0<w x)
    (hmu : ∀ x,(botMu g x:ℝ)=signed (fun _=>w x) (g.ρ x))
    (hW : ∀ i≤g.R,0<total g w i) (hC : ∀ i<g.R,∃ κ,rankCoupling g w i κ)
    {I : Finset P} (hI : lowerIdeal I) {M : ℝ} (hM : ∀ k<g.R,|pref (signed (total g w)) k|≤M)
    (he : |(idealMu g I:ℝ)|=M)
    (hu : ∀ σ : ℝ, (σ=1 ∨ σ= -1) → ∀ i<g.R,∀ j<g.R,
      pref (signed (total g w)) i=σ*M→pref (signed (total g w)) j=σ*M→i=j) :
    ∃ k<g.R,I=prefixIdeal g k ∧ |pref (signed (total g w)) k|=M := by
  have hm : ∀ i<g.R,profile g w I (i+1)≤profile g w I i := by
    intro i hi; obtain ⟨κ,hκ⟩:=hC i hi; exact profile_monotone hκ hI
  have hγ := delta_nonneg hm
  have h0 := profile_zero g hI (hW 0 (Nat.zero_le _))
  have hR := profile_top g w hI
  have h1 := delta_sum_one h0 hR
  obtain ⟨σ,hσ,hE⟩ := (weighted_bound hmu hW hC hI hM).2.mp he
  obtain ⟨k,hk,hkn⟩:=Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i∈range g.R,delta (profile g w I) i≠0 by rw [h1]; norm_num)
  have hk' := mem_range.mp hk
  have hkp : 0<delta (profile g w I) k := lt_of_le_of_ne (hγ k hk') (Ne.symm hkn)
  have hEk := hE k hk' hkp
  have hU : ∀ i<g.R,0<delta (profile g w I) i→i=k := fun i hi hp=>hu σ hσ i hi k hk' (hE i hi hp) hEk
  have hstep := unique_weight_step hk' h0 hR hm hU
  refine ⟨k,hk',ideal_of_profile_step hw hW hstep,?_⟩
  have hMn : 0≤M := (abs_nonneg _).trans (hM k hk')
  rw [hEk]; rcases hσ with rfl|rfl <;> simp [abs_of_nonneg hMn]

end Readdy
