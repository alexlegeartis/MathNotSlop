import CodeAgreement

set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open Function
open scoped BigOperators
namespace Elizalde
local instance (p:Prop):Decidable p:=Classical.propDecidable p

lemma order_agreement {n m d:ℕ} {p q:Profile n m d}(h:CodeAgreement p q)
    {a b:Fin n}(hab:p.val.val a<p.val.val b):q.val.val a<q.val.val b:=by
  by_contra! hn
  have hne:a≠b:=by intro he; subst b; exact lt_irrefl _ hab
  have hba:q.val.val b<q.val.val a:=lt_of_le_of_ne hn (fun he=>hne.symm (q.val.val.injective he))
  have hp:=rankBefore_mono (activeSet p.val.val) (show (p.val.val a).val≤(p.val.val b).val from hab.le)
  have hq:=rankBefore_mono (activeSet q.val.val) (show (q.val.val b).val≤(q.val.val a).val from hba.le)
  have hra:=same_active_rank h a
  have hrb:=same_active_rank h b
  have he:rankBefore (activeSet p.val.val) (p.val.val a).val=
      rankBefore (activeSet p.val.val) (p.val.val b).val:=by omega
  have heq:rankBefore (activeSet q.val.val) (q.val.val b).val=
      rankBefore (activeSet q.val.val) (q.val.val a).val:=by omega
  have hdp:=word_decr_of_inactive p.val.val
    (show (p.val.val a).val<(p.val.val b).val from hab) (p.val.val b).isLt
    (rank_eq_no_between hab.le he)
  have hdq:=word_decr_of_inactive q.val.val
    (show (q.val.val b).val<(q.val.val a).val from hba) (q.val.val a).isLt
    (rank_eq_no_between hba.le heq)
  rw [valueOf_position,valueOf_position] at hdp hdq
  omega

/-- The upper encoding is injective. Active-position and value subsets,
selected-pair rank order, other active word and inactive gap labels
determine the full permutation, because every run of inactive vertices
is necessarily decreasing. -/
theorem upperCode_injective (n m d:ℕ):Injective (upperCode (n:=n) (m:=m) (d:=d)):=by
  intro p q hpq
  have h:=code_agreement p q hpq
  have hmono:StrictMono (fun i:Fin n=>q.val.val (p.val.val.symm i)):=by
    intro i j hij
    apply order_agreement h
    simpa using hij
  have he:=hmono.eq_id
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro v
  have hv:=congrFun he (p.val.val v)
  simpa using hv.symm

theorem profile_card_bound (n m d:ℕ):
    Fintype.card (Profile n m d)≤
      n.choose m*n.choose d*n.choose m*n.choose (d+d)*Bcount d*
        n^(m-(d+d))*(d+1)^(n-m):=by
  exact (Fintype.card_le_of_injective upperCode (upperCode_injective n m d)).trans_eq (card_upperCode n m d)

lemma profile_sizes {n m d:ℕ} (p:Profile n m d):m≤n ∧ d+d≤m ∧ m≤4*d:=by
  refine ⟨?_,?_,?_⟩
  · have h:=Finset.card_le_card (active_sub p.val.val)
    rwa [Finset.card_range,p.property.1] at h
  · have h:=Finset.card_le_card (endpoints_active (chosenValid p.val.val))
    rwa [endpoints_card (chosenValid p.val.val).sep,p.property.1,p.property.2] at h
  · have h:=active_card_le (chosenValid p.val.val)
    rwa [p.property.1,p.property.2] at h

abbrev Possible (n m d:ℕ):Prop:=m≤n ∧ d+d≤m ∧ m≤4*d

lemma profile_empty {n m d:ℕ} (h:¬Possible n m d):Fintype.card (Profile n m d)=0:=by
  apply Fintype.card_eq_zero_iff.mpr
  exact ⟨fun p=>h (profile_sizes p)⟩

/-- The profiles partition the actual avoiders, using a fixed choice of
maximal matching. -/
theorem A_le_sum_profiles (n:ℕ):
    A n≤∑ m:Fin (n+1),∑ d:Fin (n+1),Fintype.card (Profile n m.val d.val):=by
  let e:Avoider n → Σ m:Fin (n+1),Σ d:Fin (n+1),Profile n m.val d.val:=
    fun p=>⟨⟨(activeSet p.val).card,by
        have h:=Finset.card_le_card (active_sub p.val)
        rw [Finset.card_range] at h; omega⟩,
        ⟨⟨(chosenMatch p.val).card,by
          have h:=Finset.card_le_card (match_sub_range p.val)
          rw [Finset.card_range] at h; omega⟩,⟨p,rfl,rfl⟩⟩⟩
  have hi:Injective e:=by
    intro p q he
    exact congrArg (fun a=>a.2.2.val) he
  simpa [A,Fintype.card_sigma] using Fintype.card_le_of_injective e hi

#print axioms upperCode_injective
#print axioms profile_card_bound
#print axioms A_le_sum_profiles
end Elizalde
