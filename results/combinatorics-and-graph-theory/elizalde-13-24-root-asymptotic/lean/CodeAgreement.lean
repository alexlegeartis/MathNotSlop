import Encoding

set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open Function
namespace Elizalde
local instance (p:Prop):Decidable p:=Classical.propDecidable p

lemma rank_eq_mem_inj {S:Finset ℕ} {i j:ℕ} (hi:i∈S) (hj:j∈S)
    (h:rankBefore S i=rankBefore S j):i=j:=by
  rcases lt_trichotomy i j with hlt|he|hgt
  · exact False.elim ((ne_of_lt ((rank_comp_before hi).mpr hlt)) h)
  · exact he
  · exact False.elim ((ne_of_lt ((rank_comp_before hj).mpr hgt)) h.symm)

lemma endpointIndex_congr {S T:Finset ℕ}{d:ℕ}(he:S=T)(hs:S.card=d)(ht:T.card=d)(i:PairSlots d):
    endpointIndex hs i=endpointIndex ht i:=by subst T; rfl

/-- Independent equal-code component equalities, with actual sets and
word functions made visible. -/
structure CodeAgreement {n m d:ℕ} (p q:Profile n m d):Prop where
  active:activeSet p.val.val=activeSet q.val.val
  matching:chosenMatch p.val.val=chosenMatch q.val.val
  values:activeVals p.val.val=activeVals q.val.val
  selectedValues:valueSet p.val.val (endpoints (chosenMatch p.val.val))=
    valueSet q.val.val (endpoints (chosenMatch q.val.val))
  pairs: (profilePair p).val=(profilePair q).val
  other:otherWord p=otherWord q
  gaps:inactiveGap p=inactiveGap q

lemma code_agreement {n m d:ℕ} (p q:Profile n m d) (h:upperCode p=upperCode q):CodeAgreement p q:=by
  exact ⟨congrArg (fun c:UpperCode n m d=>c.1.val) h,
    congrArg (fun c:UpperCode n m d=>c.2.1.val) h,
    congrArg (fun c:UpperCode n m d=>c.2.2.1.val) h,
    congrArg (fun c:UpperCode n m d=>c.2.2.2.1.val) h,
    congrArg (fun c:UpperCode n m d=>c.2.2.2.2.1.val) h,
    congrArg (fun c:UpperCode n m d=>c.2.2.2.2.2.1) h,
    congrArg (fun c:UpperCode n m d=>c.2.2.2.2.2.2) h⟩

lemma same_selected_word {n m d:ℕ} {p q:Profile n m d} (h:CodeAgreement p q)
    (k:ℕ) (hk:k∈endpoints (chosenMatch p.val.val)):
    word p.val.val k=word q.val.val k:=by
  let z:PairSlots d:=(endpointEquiv p.property.2 (chosenValid p.val.val).sep).symm ⟨k,hk⟩
  have he:endpointIndex p.property.2 z=k:=
    congrArg Subtype.val ((endpointEquiv p.property.2 (chosenValid p.val.val).sep).apply_symm_apply ⟨k,hk⟩)
  have he':endpointIndex q.property.2 z=k:=(endpointIndex_congr h.matching p.property.2 q.property.2 z).symm.trans he
  have hx: (extractPairs p.val.val (chosenValid p.val.val) p.property.2 z).val=
        (extractPairs q.val.val (chosenValid q.val.val) q.property.2 z).val:=by
    exact congrArg Fin.val (congrFun (congrArg (fun e:PairArr d=>e.toFun) h.pairs) z)
  rw [extract_val p.val.val (chosenValid p.val.val),extract_val q.val.val (chosenValid q.val.val),he,he'] at hx
  rw [←h.selectedValues] at hx
  apply rank_eq_mem_inj
  · exact Finset.mem_image_of_mem _ hk
  · change word q.val.val k∈valueSet p.val.val (endpoints (chosenMatch p.val.val))
    rw [h.selectedValues]
    apply Finset.mem_image_of_mem
    rwa [←h.matching]
  · exact hx

lemma same_other_word {n m d:ℕ} {p q:Profile n m d} (h:CodeAgreement p q)
    (k:ℕ) (hk:k∈otherPos p.val.val):
    word p.val.val k=word q.val.val k:=by
  have hset:otherPos p.val.val=otherPos q.val.val:=by unfold otherPos; rw [h.active,h.matching]
  have hkq:k∈otherPos q.val.val:=hset ▸ hk
  let i:=ranked (otherPos p.val.val) (otherPos_card p) ⟨k,hk⟩
  have hi:i=ranked (otherPos q.val.val) (otherPos_card q) ⟨k,hkq⟩:=by
    apply Fin.ext
    change rankBefore (otherPos p.val.val) k=rankBefore (otherPos q.val.val) k
    rw [hset]
  have he:=congrArg Fin.val (congrFun h.other i)
  rw [show i=ranked (otherPos p.val.val) (otherPos_card p) ⟨k,hk⟩ from rfl,
    otherWord_rank p ⟨k,hk⟩] at he
  rw [←show i=ranked (otherPos p.val.val) (otherPos_card p) ⟨k,hk⟩ from rfl,
    hi,otherWord_rank q ⟨k,hkq⟩] at he
  exact he

lemma same_active_word {n m d:ℕ} {p q:Profile n m d} (h:CodeAgreement p q)
    (k:ℕ) (hk:k∈activeSet p.val.val):word p.val.val k=word q.val.val k:=by
  by_cases he:k∈endpoints (chosenMatch p.val.val)
  · exact same_selected_word h k he
  · exact same_other_word h k (Finset.mem_sdiff.mpr ⟨hk,he⟩)

lemma same_active_position {n m d:ℕ} {p q:Profile n m d} (h:CodeAgreement p q)
    (v:Fin n) (hv:(p.val.val v).val∈activeSet p.val.val):p.val.val v=q.val.val v:=by
  have hh:=same_active_word h (p.val.val v).val hv
  rw [valueOf_position p.val.val v,←valueOf_position q.val.val v] at hh
  apply Fin.ext
  by_contra hn
  exact word_ne q.val.val (p.val.val v).isLt (q.val.val v).isLt hn hh.symm

lemma same_inactive_slot {n m d:ℕ} {p q:Profile n m d} (h:CodeAgreement p q)
    (v:Fin n) (hv:(p.val.val v).val∉activeSet p.val.val):
    rankBefore (chosenMatch p.val.val) (p.val.val v).val=
      rankBefore (chosenMatch q.val.val) (q.val.val v).val:=by
  have hset:inactiveVals p.val.val=inactiveVals q.val.val:=by unfold inactiveVals; rw [h.values]
  have hp: v.val∈inactiveVals p.val.val:=(inactive_iff _ _).mpr hv
  have hq:v.val∈inactiveVals q.val.val:=hset ▸ hp
  let i:=ranked (inactiveVals p.val.val) (inactiveVals_card p) ⟨v.val,hp⟩
  have hi:i=ranked (inactiveVals q.val.val) (inactiveVals_card q) ⟨v.val,hq⟩:=by
    apply Fin.ext
    change rankBefore (inactiveVals p.val.val) v.val=rankBefore (inactiveVals q.val.val) v.val
    rw [hset]
  have he:=congrArg Fin.val (congrFun h.gaps i)
  rw [show i=ranked (inactiveVals p.val.val) (inactiveVals_card p) ⟨v.val,hp⟩ from rfl,
    inactiveGap_rank p v hp] at he
  rw [←show i=ranked (inactiveVals p.val.val) (inactiveVals_card p) ⟨v.val,hp⟩ from rfl,
    hi,inactiveGap_rank q v hq] at he
  exact he

lemma same_inactive_status {n m d:ℕ} {p q:Profile n m d} (h:CodeAgreement p q)
    (v:Fin n): (p.val.val v).val∈activeSet p.val.val↔(q.val.val v).val∈activeSet q.val.val:=by
  rw [←in_activeVals_iff p.val.val v,←in_activeVals_iff q.val.val v,h.values]

lemma same_active_rank {n m d:ℕ} {p q:Profile n m d} (h:CodeAgreement p q)
    (v:Fin n):
    rankBefore (activeSet p.val.val) (p.val.val v).val=
      rankBefore (activeSet q.val.val) (q.val.val v).val:=by
  by_cases hp:(p.val.val v).val∈activeSet p.val.val
  · rw [h.active,same_active_position h v hp]
  · have hq:(q.val.val v).val∉activeSet p.val.val:=by
      rw [h.active,←same_inactive_status h v]
      exact hp
    have hh:=same_inactive_slot h v hp
    rw [←h.matching] at hh
    rw [←h.active]
    rcases lt_trichotomy (rankBefore (activeSet p.val.val) (p.val.val v).val)
        (rankBefore (activeSet p.val.val) (q.val.val v).val) with hlt|he|hgt
    · have H:=inactive_gap_strict (chosenValid p.val.val) hp hq hlt
      exact False.elim ((ne_of_lt H) hh)
    · exact he
    · have H:=inactive_gap_strict (chosenValid p.val.val) hq hp hgt
      exact False.elim ((ne_of_lt H) hh.symm)

end Elizalde
