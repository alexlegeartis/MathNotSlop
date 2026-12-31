import Ordinal
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open Function
namespace Elizalde
local instance (p:Prop):Decidable p:=Classical.propDecidable p

abbrev Bounded (n k:ℕ):={S:Finset ℕ // S∈(Finset.range n).powersetCard k}

def boundedMk {n k:ℕ} (S:Finset ℕ) (hsub:S⊆Finset.range n) (hc:S.card=k):Bounded n k:=
  ⟨S,Finset.mem_powersetCard.mpr ⟨hsub,hc⟩⟩
lemma bounded_sub {n k:ℕ} (S:Bounded n k):S.val⊆Finset.range n:=(Finset.mem_powersetCard.mp S.property).1
lemma bounded_card {n k:ℕ} (S:Bounded n k):S.val.card=k:=(Finset.mem_powersetCard.mp S.property).2
lemma card_bounded (n k:ℕ):Fintype.card (Bounded n k)=n.choose k:=by
  rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_range]

lemma word_lt {n:ℕ} (p:Perm n) {i:ℕ}(hi:i<n):word p i<n:=by
  unfold word
  rw [dif_pos hi]
  exact (p.symm ⟨i,hi⟩).isLt

def valueSet {n:ℕ} (p:Perm n) (S:Finset ℕ):Finset ℕ:=S.image (word p)

lemma valueSet_sub {n:ℕ} (p:Perm n) {S:Finset ℕ} (hs:S⊆Finset.range n):
    valueSet p S⊆Finset.range n:=by
  intro v hv
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_range.mpr (word_lt p (Finset.mem_range.mp (hs hi)))

lemma valueSet_card {n:ℕ} (p:Perm n) {S:Finset ℕ} (hs:S⊆Finset.range n):
    (valueSet p S).card=S.card:=by
  unfold valueSet
  apply Finset.card_image_of_injOn
  intro i hi j hj he
  by_contra hn
  exact word_ne p (Finset.mem_range.mp (hs hi)) (Finset.mem_range.mp (hs hj)) hn he

def valueEquiv {n:ℕ} (p:Perm n) (S:Finset ℕ) (hs:S⊆Finset.range n):
    S≃valueSet p S:=
  Equiv.ofBijective (fun i=>⟨word p i.val,Finset.mem_image_of_mem _ i.property⟩)
    ⟨by
      intro i j he
      apply Subtype.ext
      by_contra hn
      exact word_ne p (Finset.mem_range.mp (hs i.property)) (Finset.mem_range.mp (hs j.property)) hn
        (congrArg Subtype.val he),
      by
        intro v
        obtain ⟨i,hi,he⟩:=Finset.mem_image.mp v.property
        exact ⟨⟨i,hi⟩,Subtype.ext he⟩⟩

/-- All selected endpoint positions, from the separated ascent starts. -/
def endpoints (S:Finset ℕ):Finset ℕ:=S∪S.image (fun i=>i+1)

lemma endpoints_mem (S:Finset ℕ) (k:ℕ):k∈endpoints S ↔ ∃ i∈S,k=i∨k=i+1:=by
  unfold endpoints
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h|h
    · exact ⟨k,h,Or.inl rfl⟩
    · obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
      exact ⟨i,hi,Or.inr rfl⟩
  · rintro ⟨i,hi,rfl|rfl⟩
    · exact Finset.mem_union_left _ hi
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)

lemma endpoints_card {S:Finset ℕ} (hs:Sep S):(endpoints S).card=S.card+S.card:=by
  have hd:Disjoint S (S.image (fun i=>i+1)):=by
    apply Finset.disjoint_left.mpr
    intro t ht hti
    obtain ⟨i,hi,he⟩:=Finset.mem_image.mp hti
    have hn:i≠t:=by omega
    have hh:=hs i hi t ht hn
    omega
  unfold endpoints
  rw [Finset.card_union_of_disjoint hd,Finset.card_image_of_injective _ (fun a b h=>by omega)]

lemma endpoints_active {n:ℕ} {p:Perm n} {S:Finset ℕ} (H:MaxMatching p S):endpoints S⊆activeSet p:=by
  intro k hk
  obtain ⟨i,hi,hik⟩:=(endpoints_mem S k).mp hk
  exact (active_mem p k).mpr ⟨i,H.sub hi,hik⟩

lemma active_sub {n:ℕ} (p:Perm n):activeSet p⊆Finset.range n:=
  fun i hi=>Finset.mem_range.mpr (active_lt hi)
lemma endpoints_sub {n:ℕ} {p:Perm n} {S:Finset ℕ} (H:MaxMatching p S):endpoints S⊆Finset.range n:=
  (endpoints_active H).trans (active_sub p)

abbrev PairSlots (d:ℕ):=Fin d×Bool
abbrev PairArr (d:ℕ):=PairSlots d≃Fin (d+d)

def PairGood {d:ℕ} (w:PairArr d):Prop:=
  (∀ i,w (i,false)<w (i,true)) ∧
  (∀ i j,i<j→w (i,false)<w (j,false)→w (j,false)<w (i,true)→w (i,true)<w (j,true)→False)

abbrev PairObject (d:ℕ):={w:PairArr d // PairGood w}
def Bcount (d:ℕ):ℕ:=Fintype.card (PairObject d)

lemma pairSlots_card (d:ℕ):Fintype.card (PairSlots d)=d+d:=by simp [PairSlots]; omega
lemma Bcount_le (d:ℕ):Bcount d≤(d+d).factorial:=by
  have h:=Fintype.card_subtype_le (PairGood (d:=d))
  let e:=Fintype.equivFinOfCardEq (pairSlots_card d)
  have he:Fintype.card (PairArr d)=Fintype.card (Perm (d+d)):=
    Fintype.card_congr (Equiv.equivCongr e (Equiv.refl _))
  simpa [Bcount,he,Fintype.card_perm] using h

/-- Enumerate the selected endpoints by ordered pair labels and the
first/second endpoint Boolean. -/
def endpointIndex {S:Finset ℕ} {d:ℕ} (hd:S.card=d) (z:PairSlots d):ℕ:=
  (atRank S hd z.1).val + if z.2 then 1 else 0

lemma endpointIndex_mem {S:Finset ℕ} {d:ℕ} (hd:S.card=d) (z:PairSlots d):
    endpointIndex hd z∈endpoints S:=by
  apply (endpoints_mem S _).mpr
  refine ⟨(atRank S hd z.1).val,(atRank S hd z.1).property,?_⟩
  cases z.2 <;> simp [endpointIndex]

lemma endpointIndex_inj {S:Finset ℕ} {d:ℕ} (hd:S.card=d) (hs:Sep S):Injective (endpointIndex hd):=by
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  have hI:i=j:=by
    by_contra hn
    have hne:(atRank S hd i).val≠(atRank S hd j).val:=fun hh=>hn ((ranked S hd).symm.injective (Subtype.ext hh))
    have hsep:=hs _ (atRank S hd i).property _ (atRank S hd j).property hne
    cases u <;> cases v <;> change _ + (if _ then 1 else 0) = _ + (if _ then 1 else 0) at he <;> simp only [Bool.false_eq_true,if_false,if_true] at he <;> omega
  subst j
  have hU:u=v:=by cases u <;> cases v <;> simp [endpointIndex] at he ⊢
  subst v
  rfl

def endpointEquiv {S:Finset ℕ} {d:ℕ} (hd:S.card=d) (hs:Sep S):PairSlots d≃endpoints S:=
  Equiv.ofBijective (fun z=>⟨endpointIndex hd z,endpointIndex_mem hd z⟩)
    ⟨(fun a b h=>endpointIndex_inj hd hs (congrArg Subtype.val h)),by
      apply (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩ |>.2
      · intro a b h
        exact endpointIndex_inj hd hs (congrArg Subtype.val h)
      · rw [pairSlots_card,Fintype.card_coe,endpoints_card hs,hd]⟩

/-- Standardize the values of all selected actual disjoint ascents. -/
def extractPairs {n d:ℕ} (p:Perm n) {S:Finset ℕ} (H:MaxMatching p S)
    (hd:S.card=d):PairArr d:=
  (endpointEquiv hd H.sep).trans ((valueEquiv p (endpoints S) (endpoints_sub H)).trans
    (ranked (valueSet p (endpoints S)) (by rw [valueSet_card p (endpoints_sub H),endpoints_card H.sep,hd])))

lemma extract_val {n d:ℕ} (p:Perm n) {S:Finset ℕ} (H:MaxMatching p S)
    (hd:S.card=d) (i:PairSlots d):
    (extractPairs p H hd i).val=rankBefore (valueSet p (endpoints S)) (word p (endpointIndex hd i)):=rfl

lemma extract_lt {n d:ℕ} (p:Perm n) {S:Finset ℕ} (H:MaxMatching p S)
    (hd:S.card=d) (i j:PairSlots d):
    extractPairs p H hd i<extractPairs p H hd j↔
      word p (endpointIndex hd i)<word p (endpointIndex hd j):=by
  change (extractPairs p H hd i).val<(extractPairs p H hd j).val↔_
  rw [extract_val p H hd i,extract_val p H hd j]
  exact rank_comp_before (Finset.mem_image_of_mem _ (endpointIndex_mem hd i))

theorem extractGood {n d:ℕ} (p:Perm n) (hp:Avoids p) {S:Finset ℕ}
    (H:MaxMatching p S) (hd:S.card=d):PairGood (extractPairs p H hd):=by
  constructor
  · intro i
    apply (extract_lt p H hd _ _).mpr
    have hi:=(asc_mem p _).mp (H.sub (atRank S hd i).property)
    simpa [endpointIndex] using hi.2
  · intro i j hij h1 h2 h3
    let a:ℕ:=(atRank S hd i).val
    let b:ℕ:=(atRank S hd j).val
    have ha: a+1<n:=((asc_mem p a).mp (H.sub (atRank S hd i).property)).1
    have hb: b+1<n:=((asc_mem p b).mp (H.sub (atRank S hd j).property)).1
    have hab:a<b:=atRank_strict hd hij
    have hsep:=H.sep a (atRank S hd i).property b (atRank S hd j).property hab.ne
    have hab':a+1<b:=by omega
    rw [extract_lt p H hd] at h1 h2 h3
    simp only [endpointIndex,Bool.false_eq_true,if_false,if_true,Nat.add_zero] at h1 h2 h3
    let ai:Fin n:=⟨a,by omega⟩
    let ac:Fin n:=⟨a+1,ha⟩
    let bj:Fin n:=⟨b,by omega⟩
    let bd:Fin n:=⟨b+1,hb⟩
    have H1:word p ai.val<word p bj.val:=h1
    have H2:word p bj.val<word p ac.val:=h2
    have H3:word p ac.val<word p bd.val:=h3
    rw [word_at,word_at] at H1 H2 H3
    exact hp (p.symm ai) (p.symm bj) (p.symm ac) (p.symm bd) H1 H2 H3
      (by unfold Next; simp [ai,ac]) (by unfold Next; simp [bj,bd]) (by simpa [ac,bj] using hab')

#print axioms endpoints_card
#print axioms extractGood
end Elizalde
