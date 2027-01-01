import Large
import Literal
import Boundary
open Finset
namespace Trace
variable {n d s a b k c : ℕ}
noncomputable def lift (hc : c+d=n) (hca : c+a=k) (hdb : d+b=k) (hdc : 2*d<n)
    (F : Family n d s a b) : Finset (Available n s k c d) :=
  (collect F).map (choiceEquiv (s:=s) hc hca hdb hdc).toEmbedding
noncomputable def lower (hc : c+d=n) (hca : c+a=k) (hdb : d+b=k) (hdc : 2*d<n)
    (S : Finset (Available n s k c d)) : Family n d s a b :=
  fibre (S.map (choiceEquiv (s:=s) hc hca hdb hdc).symm.toEmbedding)
@[simp] lemma lift_lower (hc : c+d=n) (hca : c+a=k) (hdb : d+b=k) (hdc : 2*d<n)
    (S : Finset (Available n s k c d)) : lift hc hca hdb hdc (lower hc hca hdb hdc S)=S := by
  classical
  ext w
  simp [lift,lower]
@[simp] lemma lower_lift (hc : c+d=n) (hca : c+a=k) (hdb : d+b=k) (hdc : 2*d<n)
    (F : Family n d s a b) : lower hc hca hdb hdc (lift hc hca hdb hdc F)=F := by
  classical
  have E : ((collect F).map (choiceEquiv (s:=s) hc hca hdb hdc).toEmbedding).map
      (choiceEquiv (s:=s) hc hca hdb hdc).symm.toEmbedding=collect F := by ext w; simp
  simp [lower,lift,E]
def ActualValid (S : Finset (Available n s k c d)) : Prop :=
  ∀ u∈S,∀ v∈S,¬Disjoint u.val v.val
def ActualMax (S : Finset (Available n s k c d)) : Prop :=
  ActualValid S ∧ ∀ T : Finset (Available n s k c d), ActualValid T → T.card≤S.card
lemma lift_card (hc : c+d=n) (hca : c+a=k) (hdb : d+b=k) (hdc : 2*d<n)
    (F : Family n d s a b) : (lift hc hca hdb hdc F).card=size F := by
  simp [lift,card_collect]
lemma mem_lift_iff (hc : c+d=n) (hca : c+a=k) (hdb : d+b=k) (hdc : 2*d<n)
    (F : Family n d s a b) (w : Choice n d s a b) :
    choiceEquiv (s:=s) hc hca hdb hdc w∈lift hc hca hdb hdc F ↔ w∈collect F := by
  simp [lift]
lemma lift_valid (hc : c+d=n) (hca : c+a=k) (hdb : d+b=k) (hdc : 2*d<n)
    (F : Family n d s a b) : ActualValid (lift hc hca hdb hdc F) ↔ Valid F := by
  rw [valid_iff hdc]
  constructor
  · intro h u hu v hv hd
    exact h _ ((mem_lift_iff hc hca hdb hdc F u).mpr hu) _
      ((mem_lift_iff hc hca hdb hdc F v).mpr hv) hd
  · intro h u hu v hv hd
    let e := choiceEquiv (s:=s) hc hca hdb hdc
    have hu' : e.symm u∈collect F := (mem_lift_iff hc hca hdb hdc F _).mp (by simpa [e] using hu)
    have hv' : e.symm v∈collect F := (mem_lift_iff hc hca hdb hdc F _).mp (by simpa [e] using hv)
    have E (w : Available n s k c d) : decode (e.symm w)=w.val := congrArg Subtype.val (e.apply_symm_apply w)
    exact h _ hu' _ hv' (by rwa [E,E])
lemma lift_max (hc : c+d=n) (hca : c+a=k) (hdb : d+b=k) (hdc : 2*d<n)
    (F : Family n d s a b) : ActualMax (lift hc hca hdb hdc F) ↔ Maximal F := by
  constructor
  · rintro ⟨h,hM⟩
    refine ⟨(lift_valid hc hca hdb hdc F).mp h,fun T ht => ?_⟩
    have H := hM _ ((lift_valid hc hca hdb hdc T).mpr ht)
    simpa [lift_card] using H
  · rintro ⟨h,hM⟩
    refine ⟨(lift_valid hc hca hdb hdc F).mpr h,fun T ht => ?_⟩
    let P := lower hc hca hdb hdc T
    have H : Valid P := (lift_valid hc hca hdb hdc P).mp (by simpa [P] using ht)
    have E := hM P H
    rw [← lift_card hc hca hdb hdc P,← lift_card hc hca hdb hdc F] at E
    simpa [P] using E
lemma lift_all (hc : c+d=n) (hca : c+a=k) (hdb : d+b=k) (hdc : 2*d<n) :
    lift (s:=s) hc hca hdb hdc (fun _=>univ,fun _=>univ)=univ := by
  ext w
  let e := choiceEquiv (s:=s) hc hca hdb hdc
  have E := mem_lift_iff hc hca hdb hdc (fun _=>univ,fun _=>univ) (e.symm w)
  rw [show choiceEquiv (s:=s) hc hca hdb hdc (e.symm w)=w from e.apply_symm_apply _] at E
  rw [E]
  cases e.symm w with
  | inl v => rcases v with ⟨U,u⟩; simp
  | inr v => rcases v with ⟨U,v⟩; simp
lemma lift_low (hc : c+d=n) (hca : c+a=k) (hdb : d+b=k) (hdc : 2*d<n) :
    lift hc hca hdb hdc (allLow : Family n d s a b)=univ.filter (fun w : Available n s k c d => w.val.toLeft.card=d) := by
  classical
  ext w
  let e := choiceEquiv (s:=s) hc hca hdb hdc
  have E := mem_lift_iff hc hca hdb hdc (allLow : Family n d s a b) (e.symm w)
  rw [show choiceEquiv (s:=s) hc hca hdb hdc (e.symm w)=w from e.apply_symm_apply _] at E
  have Hd : decode (e.symm w)=w.val := congrArg Subtype.val (e.apply_symm_apply w)
  rw [E]
  simp only [mem_filter,mem_univ,true_and,← Hd]
  cases e.symm w with
  | inl v => rcases v with ⟨U,u⟩; simp [decode,allLow,compl_card]; omega
  | inr v => rcases v with ⟨U,v⟩; simp [decode,allLow,U.property]
def actualStar (i : Ground n s) : Finset (Available n s k c d) :=
  univ.filter (fun w => i ∈ w.val)
lemma lift_inStar (hc : c+d=n) (hca : c+a=k) (hdb : d+b=k) (hdc : 2*d<n)
    (i : Fin n) : lift hc hca hdb hdc (inStar i : Family n d s a b)=actualStar (Sum.inl i) := by
  classical
  ext w
  let e := choiceEquiv (s:=s) hc hca hdb hdc
  have E := mem_lift_iff hc hca hdb hdc (inStar i : Family n d s a b) (e.symm w)
  rw [show choiceEquiv (s:=s) hc hca hdb hdc (e.symm w)=w from e.apply_symm_apply _] at E
  have Hd : decode (e.symm w)=w.val := congrArg Subtype.val (e.apply_symm_apply w)
  rw [E]
  simp only [actualStar,mem_filter,mem_univ,true_and,← Hd]
  cases e.symm w with
  | inl v => rcases v with ⟨U,u⟩; simp only [collect_inl,decode,inStar,inl_mem_disjSum,mem_compl]; split_ifs <;> simp_all
  | inr v => rcases v with ⟨U,v⟩; simp only [collect_inr,decode,inStar,inl_mem_disjSum]; split_ifs <;> simp_all
lemma lift_outStar (hc : c+d=n) (hca : c+a=k) (hdb : d+b=k) (hdc : 2*d<n)
    (i : Fin s) : lift hc hca hdb hdc (outStar i : Family n d s a b)=actualStar (Sum.inr i) := by
  classical
  ext w
  let e := choiceEquiv (s:=s) hc hca hdb hdc
  have E := mem_lift_iff hc hca hdb hdc (outStar i : Family n d s a b) (e.symm w)
  rw [show choiceEquiv (s:=s) hc hca hdb hdc (e.symm w)=w from e.apply_symm_apply _] at E
  have Hd : decode (e.symm w)=w.val := congrArg Subtype.val (e.apply_symm_apply w)
  rw [E]
  simp only [actualStar,mem_filter,mem_univ,true_and,← Hd]
  cases e.symm w with
  | inl v => rcases v with ⟨U,u⟩; simp [decode,outStar]
  | inr v => rcases v with ⟨U,v⟩; simp [decode,outStar]
end Trace
