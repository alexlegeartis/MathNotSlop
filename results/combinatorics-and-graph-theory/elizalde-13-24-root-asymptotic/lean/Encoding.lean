import PairModel

set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open Function
namespace Elizalde
local instance (p:Prop):Decidable p:=Classical.propDecidable p

def chosenMatch {n:ℕ} (p:Perm n):Finset ℕ:=Classical.choose (matching_exists p)
lemma chosenValid {n:ℕ} (p:Perm n):MaxMatching p (chosenMatch p):=
  Classical.choose_spec (matching_exists p)

abbrev Profile (n m d:ℕ):={p:Avoider n // (activeSet p.val).card=m ∧ (chosenMatch p.val).card=d}

def activeVals {n:ℕ} (p:Perm n):Finset ℕ:=valueSet p (activeSet p)
def otherPos {n:ℕ} (p:Perm n):Finset ℕ:=activeSet p\endpoints (chosenMatch p)
def inactiveVals {n:ℕ} (p:Perm n):Finset ℕ:=Finset.range n\activeVals p

lemma match_sub_range {n:ℕ} (p:Perm n):chosenMatch p⊆Finset.range n:=by
  intro i hi
  exact Finset.mem_range.mpr (by have h:=((asc_mem p i).mp ((chosenValid p).sub hi)).1; omega)

lemma otherPos_card {n m d:ℕ} (p:Profile n m d):
    (otherPos p.val.val).card=m-(d+d):=by
  unfold otherPos
  rw [Finset.card_sdiff_of_subset (endpoints_active (chosenValid p.val.val)),endpoints_card (chosenValid p.val.val).sep,
    p.property.1,p.property.2]

lemma inactiveVals_card {n m d:ℕ} (p:Profile n m d):
    (inactiveVals p.val.val).card=n-m:=by
  unfold inactiveVals activeVals
  rw [Finset.card_sdiff_of_subset (valueSet_sub _ (active_sub _)),Finset.card_range,valueSet_card _ (active_sub _),p.property.1]

lemma valueOf_position {n:ℕ} (p:Perm n) (v:Fin n):
    word p (p v).val=v.val:=by rw [word_at,Equiv.symm_apply_apply]

lemma in_activeVals_iff {n:ℕ} (p:Perm n) (v:Fin n):
    v.val∈activeVals p↔(p v).val∈activeSet p:=by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩:=Finset.mem_image.mp h
    have hn: i=(p v).val:=by
      by_contra hn
      exact word_ne p (active_lt hi) (p v).isLt hn (he.trans (valueOf_position p v).symm)
    rwa [hn] at hi
  · intro h
    exact Finset.mem_image.mpr ⟨(p v).val,h,valueOf_position p v⟩

lemma inactive_iff {n:ℕ} (p:Perm n) (v:Fin n):
    v.val∈inactiveVals p↔(p v).val∉activeSet p:=by
  simp [inactiveVals,Finset.mem_sdiff,Finset.mem_range,v.isLt,in_activeVals_iff p v]

def profileActive {n m d:ℕ}(p:Profile n m d):Bounded n m:=
  boundedMk _ (active_sub p.val.val) p.property.1
def profileValues {n m d:ℕ}(p:Profile n m d):Bounded n m:=
  boundedMk (activeVals p.val.val) (valueSet_sub p.val.val (active_sub p.val.val)) ((valueSet_card p.val.val (active_sub p.val.val)).trans p.property.1)
def profileMatching {n m d:ℕ}(p:Profile n m d):Bounded n d:=
  boundedMk _ (match_sub_range p.val.val) p.property.2
def profileSelectedValues {n m d:ℕ}(p:Profile n m d):Bounded n (d+d):=
  boundedMk (valueSet p.val.val (endpoints (chosenMatch p.val.val))) (valueSet_sub p.val.val (endpoints_sub (chosenValid p.val.val))) (by
    rw [valueSet_card _ (endpoints_sub (chosenValid p.val.val)),endpoints_card (chosenValid p.val.val).sep,p.property.2])

def profilePair {n m d:ℕ}(p:Profile n m d):PairObject d:=
  ⟨extractPairs p.val.val (chosenValid p.val.val) p.property.2,
   extractGood p.val.val p.val.property (chosenValid p.val.val) p.property.2⟩

def otherWord {n m d:ℕ}(p:Profile n m d)(i:Fin (m-(d+d))):Fin n:=
  let k:=atRank (otherPos p.val.val) (otherPos_card p) i
  ⟨word p.val.val k.val,word_lt p.val.val (active_lt (Finset.mem_sdiff.mp k.property).1)⟩

def inactiveGap {n m d:ℕ}(p:Profile n m d)(i:Fin (n-m)):Fin (d+1):=
  let v:=atRank (inactiveVals p.val.val) (inactiveVals_card p) i
  let a:Fin n:=⟨v.val,Finset.mem_range.mp (Finset.mem_sdiff.mp v.property).1⟩
  ⟨rankBefore (chosenMatch p.val.val) (p.val.val a).val,by
    have h:=rankBefore_le (chosenMatch p.val.val) (p.val.val a).val
    rw [p.property.2] at h
    omega⟩

abbrev UpperCode (n m d:ℕ):=
  Bounded n m × Bounded n d × Bounded n m × Bounded n (d+d) ×
    PairObject d × (Fin (m-(d+d))→Fin n) × (Fin (n-m)→Fin (d+1))

def upperCode {n m d:ℕ}(p:Profile n m d):UpperCode n m d:=
  (profileActive p,profileMatching p,profileValues p,profileSelectedValues p,
    profilePair p,otherWord p,inactiveGap p)

lemma otherWord_rank {n m d:ℕ}(p:Profile n m d) (k:otherPos p.val.val):
    (otherWord p (ranked _ (otherPos_card p) k)).val=word p.val.val k.val:=by
  unfold otherWord at *
  simp [atRank]

lemma inactiveGap_rank {n m d:ℕ}(p:Profile n m d) (v:Fin n) (hv:v.val∈inactiveVals p.val.val):
    (inactiveGap p (ranked _ (inactiveVals_card p) ⟨v.val,hv⟩)).val=
      rankBefore (chosenMatch p.val.val) (p.val.val v).val:=by
  unfold inactiveGap
  simp [atRank]

/-- Unit-size-independent code cardinal, including only genuine paired
rank order counts and standard powers/subset counts. -/
theorem card_upperCode (n m d:ℕ):
    Fintype.card (UpperCode n m d)=
      n.choose m*n.choose d*n.choose m*n.choose (d+d)*Bcount d*
        n^(m-(d+d))*(d+1)^(n-m):=by
  simp [UpperCode,Fintype.card_prod,card_bounded,Bcount,Fintype.card_fun]
  ac_rfl

end Elizalde
