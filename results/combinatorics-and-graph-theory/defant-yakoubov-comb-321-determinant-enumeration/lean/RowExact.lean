import RowUpper

namespace DY
open Finset Function
noncomputable section

def spineEmbed (s:ℕ) : Label s ↪ Label (s*2) :=
  ⟨fun v=>⟨v.val,by have hv:=v.isLt; omega⟩,by
    intro a b h
    exact Fin.ext (congrArg (fun x:Label (s*2)=>x.val) h)⟩

theorem spine_val {s} (v:Label s) : (spineEmbed s v).val=v.val:=rfl

theorem canon_top_mem {s} (p:GoodPerm (alphaEdges s 2)) (v:Label s) (hv:v∈downSet p) :
    topEmbed s v∈excedanceValues p.val := by
  rw [←top_downSet p]
  exact mem_map.mpr ⟨v,hv,rfl⟩

theorem row_canonical_positions {s} (p:GoodPerm (alphaEdges s 2)) :
    (fun j:Fin (downSet p).card=>p.val (topEmbed s (enum (downSet p) j)))=
      (excPositions p.val).orderEmbOfFin (down_card p).symm := by
  apply Finset.orderEmbOfFin_unique _
  · intro j
    exact mem_image_of_mem p.val (canon_top_mem p _ (enum_mem _ _))
  · intro j k hjk
    exact excedance_mono p.val p.prop.1 (canon_top_mem p _ (enum_mem _ _))
      ((top_strict s) ((enum (downSet p)).strictMono hjk))

def rowPairOfPerm {s} (p:GoodPerm (alphaEdges s 2)) : RowPair s := by
  let W:=downSet p
  let I:=excPositions p.val
  let d:EqualPair s:=⟨(W,I),down_card p⟩
  refine ⟨d,?_⟩
  intro j
  let v:=enum W j
  let b:=topEmbed s v
  let a:=spineEmbed s v
  let i:=I.orderEmbOfFin (down_card p).symm j
  have hp:p.val b=i:=congrFun (row_canonical_positions p) j
  have hb:b∈excedanceValues p.val:=canon_top_mem p v (enum_mem W j)
  have he:alphaEdges s 2 a b:=by
    have hn:¬b.val<s:=by change ¬s+v.val<s; omega
    unfold alphaEdges
    rw [if_neg hn]
    change v.val+s=s+v.val
    omega
  have hab:p.val a<p.val b:=p.prop.2 a b he
  have han:a∉excedanceValues p.val:=by
    intro ha
    have htail:=alpha_tail p a ha
    have hv:=v.isLt
    change s≤v.val at htail
    omega
  have pai:p.val a∈Iᶜ:=mem_compl.mpr (fun hm=>by
    obtain ⟨c,hc,hca⟩:=mem_image.mp hm
    rw [p.val.injective hca] at hc
    exact han hc)
  have hr:=matchPerm_compl_rank (excedanceValues p.val) I (exc_pos_card p.val).symm han
  rw [match_recover_sets p.val p.prop.1] at hr
  have har:countLE (excedanceValues p.val)ᶜ a=a.val+1:=by
    rw [←top_downSet p]
    exact parent_rank_twoRow W a v.isLt
  have hI:countLT I i=j.val:=countLT_orderEmb I (down_card p).symm j
  have hj:=countLT_compl I i
  rw [hI] at hj
  have hcmp:countLE Iᶜ (p.val a)≤countLT Iᶜ i:=(count_rank_compare pai).1 (hp▸hab)
  rw [hr,har] at hcmp
  have hu:p.val b<b:=(excedance_iff_pos_lt p.val p.prop.1 b).1 hb
  rw [hp] at hu
  change i.val<s+v.val at hu
  change a.val+1≤countLT Iᶜ i at hcmp
  change (v.val+1)≤countLT Iᶜ i at hcmp
  change v.val+j.val+1 ≤ i.val ∧ i.val < s+v.val
  exact ⟨by omega,hu⟩

theorem rowPerm_surj {s} (hs:0<s) : Surjective (rowPerm (s:=s) hs) := by
  intro p
  let d:=rowPairOfPerm p
  refine ⟨d,?_⟩
  apply pair_inj_actual
  · apply top_set_inj
    rw [top_downSet,top_downSet,rowPerm_W]
    exact top_downSet p
  · rw [rowPerm_I]
    rfl

/-- Exact two-row pair characterization (Defant's earlier Theorem
3.3), here established directly using the general encoding. -/
def twoRowEquiv {s:ℕ} (hs:0<s) : RowPair s ≃ GoodPerm (alphaEdges s 2) :=
  Equiv.ofBijective (rowPerm hs) ⟨rowPerm_inj hs,rowPerm_surj hs⟩

theorem twoRow_count {s:ℕ} (hs:0<s) :
    Fintype.card (RowPair s)=countGood (alphaEdges s 2) :=
  Fintype.card_congr (twoRowEquiv hs)

end
end DY
