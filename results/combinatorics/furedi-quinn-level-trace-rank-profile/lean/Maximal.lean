import Origins
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
open Finset
open scoped BigOperators Classical
namespace FQ
noncomputable section
variable {α : Type*} [DecidableEq α]

def small (X : Finset α) (r : ℕ) : Fam α := X.powerset.filter fun d=>d.card≤r
@[simp] lemma mem_small {X d : Finset α} {r : ℕ} : d∈small X r ↔ d⊆X ∧ d.card≤r := by
  simp [small]
structure MaxCube (X : Finset α) (U : Fam α) (r l : ℕ) : Prop where
  on : On X U
  rle : r≤X.card
  lle : l≤X.card-r
  size : U.card=(small X r).card
  top : ∀ d⊆X, d.card=r → ∃ a,Cube U a d ∧ a.card=l

lemma small_le_strong {X : Finset α} {U : Fam α} {r l : ℕ}
    (hr : r≤X.card) (H : ∀ d⊆X,d.card=r→∃ a,Cube U a d ∧ a.card=l) :
    small X r⊆strong U := by
  intro d hd
  obtain ⟨hdX,hdr⟩:=mem_small.mp hd
  obtain ⟨e,hde,heX,he⟩:=exists_subsuperset_card_eq hdX hdr hr
  obtain ⟨a,ha,-⟩:=H e heX he
  exact mem_strong.mpr ⟨a,cube_restrict ha hde⟩

lemma MaxCube.strong_eq {X : Finset α} {U : Fam α} {r l : ℕ}
    (h : MaxCube X U r l) : strong U=small X r := by
  apply (eq_of_subset_of_card_le (small_le_strong h.rle h.top) _).symm
  exact (strong_lower U).trans_eq h.size
lemma MaxCube.ext {X : Finset α} {U : Fam α} {r l : ℕ}
    (h : MaxCube X U r l) : Ext U := by
  unfold Ext; rw [h.strong_eq,h.size]
lemma MaxCube.weak_eq {X : Finset α} {U : Fam α} {r l : ℕ}
    (h : MaxCube X U r l) : U.shatterer=small X r := by
  rw [← eq_weak _ h.ext,h.strong_eq]

lemma MaxCube.rank {X : Finset α} {U : Fam α} {r l : ℕ}
    (h : MaxCube X U r l) {u : Finset α} (hu : u∈U) : l≤u.card ∧ u.card≤l+r := by
  let V:=U.filter fun u=>l≤u.card ∧ u.card≤l+r
  have H : ∀ d⊆X,d.card=r→∃ a,Cube V a d ∧ a.card=l := by
    intro d hd hd'
    obtain ⟨a,ha,hac⟩:=h.top d hd hd'
    refine ⟨a,⟨ha.1,?_⟩,hac⟩
    intro s hs
    have Hc := card_union_of_disjoint (Disjoint.mono_right hs ha.1)
    have Hs := card_le_card hs
    rw [hac,hd'] at *
    exact mem_filter.mpr ⟨ha.2 s hs,by omega⟩
  have Hcard : U.card≤V.card := by
    rw [h.size]
    exact (card_le_card (small_le_strong h.rle H)).trans (strong_lower V)
  have he : V=U := eq_of_subset_of_card_le (filter_subset _ _) Hcard
  exact (mem_filter.mp (show u∈V from he.symm ▸ hu)).2

lemma MaxCube.origins {X : Finset α} {U : Fam α} {r l : ℕ}
    (h : MaxCube X U r l) {T : Finset α} (hTX : T⊆X) (hTr : T.card≤r) :
    MaxCube (X\T) (FQ.origins U T) (r-T.card) l := by
  have hcard := card_sdiff_of_subset hTX
  have hrX := h.rle
  have hTXc := card_le_card hTX
  have hrr : r-T.card≤(X\T).card := by omega
  have hll : l≤(X\T).card-(r-T.card) := by have H := h.lle; omega
  have hO := origins_on h.on T
  have hExt := origins_ext U h.ext T
  have HE : strong (FQ.origins U T)=small (X\T) (r-T.card) := by
    ext d
    constructor
    · intro hd
      have hd' := mem_powerset.mp ((strong_on hO) hd)
      have hdT : Disjoint T d := disjoint_left.mpr fun x hx hy=>(mem_sdiff.mp (hd' hy)).2 hx
      have H := (strong_origins U hdT).mp hd
      rw [h.strong_eq] at H
      have Hc := card_union_of_disjoint hdT
      exact mem_small.mpr ⟨hd',by have H' := (mem_small.mp H).2; omega⟩
    · intro hd
      obtain ⟨hdX,hdr⟩:=mem_small.mp hd
      have hdT : Disjoint T d := disjoint_left.mpr fun x hx hy=>(mem_sdiff.mp (hdX hy)).2 hx
      apply (strong_origins U hdT).mpr
      rw [h.strong_eq]
      have HD : d⊆X:=hdX.trans sdiff_subset
      have Hc := card_union_of_disjoint hdT
      exact mem_small.mpr ⟨union_subset hTX HD,by omega⟩
  refine ⟨hO,hrr,hll,?_,?_⟩
  · rw [← hExt,HE]
  · intro d hd hdc
    have hdT : Disjoint T d := disjoint_left.mpr fun x hx hy=>(mem_sdiff.mp (hd hy)).2 hx
    have hC : (T∪d).card=r := by rw [card_union_of_disjoint hdT,hdc]; omega
    obtain ⟨a,ha,hal⟩:=h.top (T∪d) (union_subset hTX (hd.trans sdiff_subset)) hC
    refine ⟨a,?_,hal⟩
    rw [← mem_origins,origins_comp U hdT,mem_origins]
    exact ha

#print axioms MaxCube.rank
#print axioms MaxCube.origins
end
end FQ
