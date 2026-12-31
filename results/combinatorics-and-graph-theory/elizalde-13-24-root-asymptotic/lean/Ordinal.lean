import Matching

set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open Function
namespace Elizalde
local instance (p:Prop):Decidable p:=Classical.propDecidable p

lemma rank_member_lt {S:Finset ℕ} {i:ℕ} (hi:i∈S):rankBefore S i<S.card:=by
  exact (rankBefore_strict (by omega) hi le_rfl (Nat.lt_succ_self i)).trans_le (rankBefore_le S (i+1))

def rankMember (S:Finset ℕ) (i:S):Fin S.card:=⟨rankBefore S i.val,rank_member_lt i.property⟩

lemma rankMember_strict (S:Finset ℕ):StrictMono (rankMember S):=by
  intro i j hij
  exact rankBefore_strict (show i.val≤j.val from hij.le) i.property le_rfl hij

def rankEquiv (S:Finset ℕ):S≃Fin S.card:=
  Equiv.ofBijective (rankMember S) ⟨(rankMember_strict S).injective,by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(rankMember_strict S).injective,by simp⟩ |>.2⟩

/-- Rank in a finite set of natural indices; choice of size is explicit
so encoding different sets of the same cardinality has the same codomain. -/
def ranked (S:Finset ℕ) {m:ℕ} (hm:S.card=m):S≃Fin m:=
  (rankEquiv S).trans (Fin.castOrderIso hm).toEquiv

lemma ranked_val (S:Finset ℕ) {m:ℕ} (hm:S.card=m) (i:S):
    (ranked S hm i).val=rankBefore S i.val:=rfl

def atRank (S:Finset ℕ) {m:ℕ} (hm:S.card=m) (i:Fin m):S:=(ranked S hm).symm i

lemma atRank_rank {S:Finset ℕ} {m:ℕ} (hm:S.card=m) (i:Fin m):
    rankBefore S (atRank S hm i).val=i.val:=by
  have h:=congrArg Fin.val ((ranked S hm).apply_symm_apply i)
  exact h

lemma atRank_strict {S:Finset ℕ} {m:ℕ} (hm:S.card=m):StrictMono (atRank S hm):=by
  intro i j hij
  by_contra! h
  have hh:=rankBefore_mono S (show (atRank S hm j).val≤(atRank S hm i).val from h)
  rw [atRank_rank hm j,atRank_rank hm i] at hh
  exact (not_le_of_gt hij) hh

lemma rank_comp_before {S:Finset ℕ} {k i:ℕ} (hk:k∈S):
    rankBefore S k<rankBefore S i ↔ k<i:=by
  constructor
  · intro h
    by_contra! hn
    exact (not_le_of_gt h) (rankBefore_mono S hn)
  · intro h
    exact rankBefore_strict h.le hk le_rfl h

lemma atRank_before_iff {S:Finset ℕ} {m:ℕ} (hm:S.card=m) (k:Fin m) (i:ℕ):
    (atRank S hm k).val<i ↔ k.val<rankBefore S i:=by
  rw [←rank_comp_before (atRank S hm k).property,atRank_rank hm k]

lemma rank_eq_no_between {S:Finset ℕ} {i j:ℕ} (hi:i≤j)
    (h:rankBefore S i=rankBefore S j):
    ∀ k, i≤k→k<j→k∉S:=by
  intro k hk hj hkS
  have hlt:=rankBefore_strict hi hkS hk hj
  omega

lemma word_decr_of_inactive {n:ℕ} (p:Perm n) {i j:ℕ} (hi:i<j) (hj:j<n)
    (h:∀ k, i≤k→k<j→k∉activeSet p):word p j<word p i:=by
  induction j,hi using Nat.le_induction with
  | base =>
    have hi':i+1<n:=hj
    have hnot:i∉ascSet p:=fun hs=>h i le_rfl (Nat.lt_succ_self i) ((active_mem p i).mpr ⟨i,hs,Or.inl rfl⟩)
    have hp:¬word p i<word p (i+1):=fun hh=>hnot ((asc_mem p i).mpr ⟨hi',hh⟩)
    exact lt_of_le_of_ne (le_of_not_gt hp) (word_ne p (i:=i) (j:=i+1) (by omega) hi' (by omega)).symm
  | succ j hj₀ ih =>
    have hnot:j∉ascSet p:=fun hs=>h j (by omega) (Nat.lt_succ_self j) ((active_mem p j).mpr ⟨j,hs,Or.inl rfl⟩)
    have hp:¬word p j<word p (j+1):=fun hh=>hnot ((asc_mem p j).mpr ⟨hj,hh⟩)
    have hstep:word p (j+1)<word p j:=lt_of_le_of_ne (le_of_not_gt hp) (word_ne p (i:=j) (j:=j+1) (by omega) hj (by omega)).symm
    exact hstep.trans (ih (by omega) (fun k hk hkj=>h k hk (by omega)))

end Elizalde
