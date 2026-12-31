import Lower
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open Function
namespace Elizalde
local instance (p:Prop):Decidable p:=Classical.propDecidable p

/-- Natural-index version of the actual word, used only at positions
strictly below n. -/
def word {n:ℕ} (p:Perm n) (i:ℕ):ℕ:=if h:i<n then (p.symm ⟨i,h⟩).val else 0

lemma word_at {n:ℕ} (p:Perm n) (i:Fin n):word p i.val=(p.symm i).val:=by
  unfold word
  rw [dif_pos i.isLt]

lemma word_ne {n:ℕ} (p:Perm n) {i j:ℕ} (hi:i<n) (hj:j<n) (hne:i≠j):word p i≠word p j:=by
  intro he
  unfold word at he
  rw [dif_pos hi,dif_pos hj] at he
  have hh:=p.symm.injective (Fin.ext he)
  exact hne (congrArg Fin.val hh)

def ascSet {n:ℕ} (p:Perm n):Finset ℕ:=
  (Finset.range n).filter (fun i=>i+1<n ∧ word p i<word p (i+1))

lemma asc_mem {n:ℕ} (p:Perm n) (i:ℕ):i∈ascSet p ↔ i+1<n ∧ word p i<word p (i+1):=by
  simp [ascSet]
  omega

def activeSet {n:ℕ} (p:Perm n):Finset ℕ:=
  (Finset.range n).filter (fun i=>∃ k∈ascSet p,i=k∨i=k+1)

lemma active_mem {n:ℕ} (p:Perm n) (i:ℕ):i∈activeSet p ↔ ∃ k∈ascSet p,i=k∨i=k+1:=by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · rintro ⟨k,hk,hik⟩
    have h: k+1<n:=((asc_mem p k).mp hk).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),k,hk,hik⟩

lemma active_lt {n:ℕ} {p:Perm n} {i:ℕ}(h:i∈activeSet p):i<n:=
  Finset.mem_range.mp (Finset.mem_filter.mp h).1

def Sep (S:Finset ℕ):Prop:=∀ i∈S,∀ j∈S,i≠j→i+1<j∨j+1<i

structure MaxMatching {n:ℕ} (p:Perm n) (S:Finset ℕ):Prop where
  sub:S⊆ascSet p
  sep:Sep S
  dominates:∀ k∈ascSet p,∃ j∈S,j≤k+1 ∧ k≤j+1

/-- A maximal disjoint selection of actual ascents. -/
theorem matching_exists {n:ℕ} (p:Perm n):∃ S:Finset ℕ,MaxMatching p S:=by
  let F:Finset (Finset ℕ):=(ascSet p).powerset.filter Sep
  have hF:F.Nonempty:=⟨∅,by simp [F,Sep]⟩
  obtain ⟨S,hS,hmax⟩:=Finset.exists_max_image F Finset.card hF
  have hs:S⊆ascSet p:=Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hsep:Sep S:=(Finset.mem_filter.mp hS).2
  refine ⟨S,⟨hs,hsep,?_⟩⟩
  intro k hk
  by_contra! hn
  have hkn:k∉S:=by intro hh; have :=hn k hh; omega
  have hnsep:Sep (insert k S):=by
    intro i hi j hj hij
    have hI:=Finset.mem_insert.mp hi
    have hJ:=Finset.mem_insert.mp hj
    rcases hI with hI|hI <;> rcases hJ with hJ|hJ
    · exact False.elim (hij (hI.trans hJ.symm))
    · subst i; have hh:=hn j hJ; omega
    · subst j; have hh:=hn i hI; omega
    · exact hsep i hI j hJ hij
  have hmem:insert k S∈F:=Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hk,hs⟩),hnsep⟩
  have H:=hmax _ hmem
  rw [Finset.card_insert_of_notMem hkn] at H
  omega

lemma active_near_matching {n:ℕ} {p:Perm n} {S:Finset ℕ} (H:MaxMatching p S)
    {i:ℕ} (hi:i∈activeSet p):∃ j∈S,j≤i+1 ∧ i≤j+2:=by
  obtain ⟨k,hk,hik⟩:=(active_mem p i).mp hi
  obtain ⟨j,hj,h1,h2⟩:=H.dominates k hk
  exact ⟨j,hj,by omega,by omega⟩

/-- Maximal matching covers all active vertices by four-position
neighborhoods, enough for the sharp asymptotic (the constant four is
irrelevant in the exponential error). -/
theorem active_card_le {n:ℕ} {p:Perm n} {S:Finset ℕ} (H:MaxMatching p S):
    (activeSet p).card≤4*S.card:=by
  let pick (i:activeSet p):S:=⟨Classical.choose (active_near_matching H i.property),
    (Classical.choose_spec (active_near_matching H i.property)).1⟩
  have hp (i:activeSet p):(pick i).val≤i.val+1 ∧ i.val≤(pick i).val+2:=
    (Classical.choose_spec (active_near_matching H i.property)).2
  let code (i:activeSet p):S×Fin 4:=(pick i,⟨i.val+1-(pick i).val,by have :=hp i; omega⟩)
  have hinj:Injective code:=by
    intro i j he
    have h1: (pick i).val=(pick j).val:=congrArg (fun z:S×Fin 4=>z.1.val) he
    have h2:i.val+1-(pick i).val=j.val+1-(pick j).val:=
      congrArg (fun z:S×Fin 4=>z.2.val) he
    apply Subtype.ext
    have hpi:=hp i
    have hpj:=hp j
    omega
  have h:=Fintype.card_le_of_injective code hinj
  simpa [Nat.mul_comm,Fintype.card_prod] using h

def rankBefore (S:Finset ℕ) (i:ℕ):ℕ:=(S.filter (fun k=>k<i)).card

lemma rankBefore_le (S:Finset ℕ) (i:ℕ):rankBefore S i≤S.card:=Finset.card_filter_le _ _

lemma rankBefore_mono (S:Finset ℕ) {i j:ℕ} (h:i≤j):rankBefore S i≤rankBefore S j:=by
  unfold rankBefore
  exact Finset.card_le_card (fun k hk=>Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hk).1,lt_of_lt_of_le (Finset.mem_filter.mp hk).2 h⟩)

lemma rankBefore_strict {S:Finset ℕ} {i j:ℕ} (hij:i≤j) {k:ℕ} (hk:k∈S)
    (hi:i≤k) (hj:k<j):rankBefore S i<rankBefore S j:=by
  unfold rankBefore
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro t ht
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,(Finset.mem_filter.mp ht).2.trans_le hij⟩
  · intro he
    have hh:k∈S.filter (fun t=>t<j):=Finset.mem_filter.mpr ⟨hk,hj⟩
    rw [←he] at hh
    exact (not_lt_of_ge hi) (Finset.mem_filter.mp hh).2

lemma rankBefore_gap_witness {S:Finset ℕ} {i j:ℕ} (h:rankBefore S i<rankBefore S j):
    ∃ k∈S,i≤k∧k<j:=by
  by_contra! hn
  have HS:S.filter (fun k=>k<j)⊆S.filter (fun k=>k<i):=by
    intro k hk
    obtain ⟨hm,hlt⟩:=Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hm,lt_of_not_ge (fun hi=>(not_lt_of_ge (hn k hm hi)) hlt)⟩
  exact (not_le_of_gt h) (Finset.card_le_card HS)

/-- If two inactive vertices have distinct active-prefix ranks, a
chosen disjoint ascent lies between them. Consequently at most d+1
distinct singleton gaps are occupied. -/
lemma inactive_gap_strict {n:ℕ} {p:Perm n} {S:Finset ℕ} (H:MaxMatching p S)
    {i j:ℕ} (hi:i∉activeSet p) (hj:j∉activeSet p)
    (h:rankBefore (activeSet p) i<rankBefore (activeSet p) j):
    rankBefore S i<rankBefore S j:=by
  obtain ⟨k,hk,hik,hkj⟩:=rankBefore_gap_witness h
  obtain ⟨a,ha,hka⟩:=(active_mem p k).mp hk
  have hA:a∈activeSet p:=(active_mem p a).mpr ⟨a,ha,Or.inl rfl⟩
  have hA':a+1∈activeSet p:=(active_mem p (a+1)).mpr ⟨a,ha,Or.inr rfl⟩
  have h1:i<a:=by
    have hh:i≠a:=fun e=>hi (e.symm ▸ hA)
    have hh':i≠a+1:=fun e=>hi (e.symm ▸ hA')
    omega
  have h2:a+1<j:=by
    have hh:j≠a:=fun e=>hj (e.symm ▸ hA)
    have hh':j≠a+1:=fun e=>hj (e.symm ▸ hA')
    omega
  obtain ⟨b,hb,hba,hab⟩:=H.dominates a ha
  have hB:b∈activeSet p:=(active_mem p b).mpr ⟨b,H.sub hb,Or.inl rfl⟩
  have hib:i≤b:=by omega
  have hbj:b<j:=by omega
  exact rankBefore_strict (by omega) hb hib hbj

end Elizalde
