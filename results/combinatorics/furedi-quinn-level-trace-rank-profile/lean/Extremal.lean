import Slices
open Finset
open scoped BigOperators Classical
namespace FQ
noncomputable section
variable {α : Type*} [DecidableEq α]

def Ext (U : Fam α) : Prop := (strong U).card=U.card
lemma ext_slice_basic (U : Fam α) (x : α) (h : Ext U) :
    Ext (slice0 U x) ∧ Ext (slice1 U x) ∧
    strong (slice0 U x∩slice1 U x)=strong (slice0 U x)∩strong (slice1 U x) := by
  let A:=slice0 U x
  let B:=slice1 U x
  have H := card_le_card (strong_inter_sub A B)
  have hA:=strong_lower A
  have hB:=strong_lower B
  have E := card_union_add_card_inter (strong A) (strong B)
  have E' := card_memberSubfamily_add_card_nonMemberSubfamily x U
  have E'' := strong_card_slice U x
  have he : (strong U).card=U.card := h
  change B.card+A.card=U.card at E'
  change (strong U).card=(strong A∪strong B).card+(strong (A∩B)).card at E''
  have ha : Ext A := by unfold Ext; omega
  have hb : Ext B := by unfold Ext; omega
  have hi : strong (A∩B)=strong A∩strong B :=
    eq_of_subset_of_card_le (strong_inter_sub A B) (by omega)
  exact ⟨ha,hb,hi⟩

lemma eq_weak_of_ext {X : Finset α} {U : Fam α} (hU : On X U) (h : Ext U) :
    strong U=U.shatterer := by
  induction X using Finset.induction_on generalizing U with
  | empty =>
    have H : U⊆{∅} := by simpa [On] using hU
    rcases subset_singleton_iff.mp H with H|H
    · rw [H,strong_empty]; simp [shatterer]
    · rw [H,strong_singleton_empty]; apply Subset.antisymm
      · have HH := strong_le_weak ({∅} : Fam α)
        rw [strong_singleton_empty] at HH
        exact HH
      · have K : On (∅ : Finset α) ({∅} : Fam α) := by simp [On]
        simpa [On] using weak_on K
  | insert x X hx ih =>
    let A:=slice0 U x
    let B:=slice1 U x
    let I:=A∩B
    let W:=A∪B
    obtain ⟨hA,hB,hI⟩:=ext_slice_basic U x h
    change Ext A at hA
    change Ext B at hB
    change strong I=strong A∩strong B at hI
    have hAX : On X A := by simpa [erase_insert hx] using slice0_on hU x
    have hBX : On X B := by simpa [erase_insert hx] using slice1_on hU x
    have hAw := ih hAX hA
    have hBw := ih hBX hB
    have hIW : I.shatterer⊆strong I := by
      intro d hd
      rw [hI,hAw,hBw]
      exact mem_inter.mpr ⟨shatterer_mono inter_subset_left hd,shatterer_mono inter_subset_right hd⟩
    have hIext : Ext I := le_antisymm (strong_lower I) ((card_le_card_shatterer I).trans (card_le_card hIW))
    have hWext : Ext W := by
      apply le_antisymm (strong_lower W)
      have HS : strong A ∪ strong B⊆strong W :=
        union_subset (strong_mono subset_union_left) (strong_mono subset_union_right)
      have E := card_union_add_card_inter (strong A) (strong B)
      have E' := card_union_add_card_inter A B
      have EA := hA
      have EB := hB
      have EI := hIext
      unfold Ext at EA EB EI
      rw [← hI,EI,EA,EB] at E
      have HC := card_le_card HS
      change W.card+I.card=A.card+B.card at E'
      omega
    have hWX : On X W := union_subset hAX hBX
    have hWw := ih hWX hWext
    have HE : U.shatterer.card=U.card := by
      rw [← card_memberSubfamily_add_card_nonMemberSubfamily x U.shatterer]
      change (slice1 U.shatterer x).card+(slice0 U.shatterer x).card=U.card
      rw [weak_slice0,weak_slice1]
      change (A.shatterer∩B.shatterer).card+W.shatterer.card=U.card
      rw [← hAw,← hBw,← hI,← hWw]
      rw [show (strong I).card=I.card from hIext,show (strong W).card=W.card from hWext]
      rw [add_comm]
      change (A∪B).card+(A∩B).card=U.card
      rw [card_union_add_card_inter, add_comm]
      exact card_memberSubfamily_add_card_nonMemberSubfamily x U
    exact eq_of_subset_of_card_le (strong_le_weak U) (by rw [HE,h])

lemma eq_weak (U : Fam α) (h : Ext U) : strong U=U.shatterer := by
  apply eq_weak_of_ext (X:=U.sup id) _ h
  intro a ha
  exact mem_powerset.mpr (le_sup (f:=id) ha)

lemma ext_slices (U : Fam α) (x : α) (h : Ext U) :
    Ext (slice0 U x) ∧ Ext (slice1 U x) ∧ Ext (slice0 U x ∩ slice1 U x) := by
  obtain ⟨ha,hb,hI⟩ := ext_slice_basic U x h
  refine ⟨ha,hb,?_⟩
  apply le_antisymm (strong_lower _)
  apply (card_le_card_shatterer _).trans
  apply card_le_card
  intro d hd
  rw [hI,eq_weak _ ha,eq_weak _ hb]
  exact mem_inter.mpr ⟨shatterer_mono inter_subset_left hd,shatterer_mono inter_subset_right hd⟩

lemma nonempty_inter_of_ext (U : Fam α) (x : α) (h : Ext U)
    (hA : (slice0 U x).Nonempty) (hB : (slice1 U x).Nonempty) :
    (slice0 U x ∩ slice1 U x).Nonempty := by
  apply empty_mem_strong.mp
  rw [(ext_slice_basic U x h).2.2]
  exact mem_inter.mpr ⟨empty_mem_strong.mpr hA,empty_mem_strong.mpr hB⟩

#print axioms eq_weak
#print axioms ext_slices
end
end FQ
