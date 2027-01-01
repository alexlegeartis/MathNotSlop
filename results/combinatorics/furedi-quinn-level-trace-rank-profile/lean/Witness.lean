import Pattern
open Finset
open scoped BigOperators Classical
namespace FQ
noncomputable section
variable {α : Type*} [LinearOrder α]

/-- The p smallest members of S, as a set; only their order separation is needed. -/
lemma ordered_cut (S : Finset α) (p : ℕ) (hp : p≤S.card) :
    ∃ P⊆S,P.card=p ∧ ∀ x∈P,∀ y∈S\P,x<y := by
  induction S using Finset.induction_on_min generalizing p with
  | empty =>
    have h : p=0 := by simpa using hp
    subst p
    exact ⟨∅,empty_subset _,rfl,by simp⟩
  | insert x S hm ih =>
    have hx : x∉S := fun h=>lt_irrefl _ (hm x h)
    cases p with
    | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
    | succ p =>
      have hP : p≤S.card := by rw [card_insert_of_notMem hx] at hp; omega
      obtain ⟨P,hPS,hPc,H⟩:=ih p hP
      refine ⟨insert x P,insert_subset_insert _ hPS,by rw [card_insert_of_notMem (notMem_mono hPS hx),hPc],?_⟩
      intro y hy z hz
      have hz' : z∈S\P := by
        obtain ⟨hzS,hzP⟩:=mem_sdiff.mp hz
        simp only [mem_insert,not_or] at hzP
        exact mem_sdiff.mpr ⟨(mem_insert.mp hzS).resolve_left hzP.1,hzP.2⟩
      rcases mem_insert.mp hy with rfl|hy
      · exact hm z (mem_sdiff.mp hz').1
      · exact H y hy z hz'

lemma pattern_top (X : Finset α) (t l : ℕ) (ht : t≤X.card) (hl : l≤t) :
    ∀ d⊆X,d.card=X.card-t→∃ a,Cube (patternFamily X l (t-l)) a d ∧ a.card=l := by
  intro d hd hdc
  let S:=X\d
  have hSc : S.card=t := by change (X\d).card=t; rw [card_sdiff_of_subset hd,hdc]; omega
  obtain ⟨P,hPS,hPc,H⟩ := ordered_cut S l (by rwa [hSc])
  have hPX : P⊆X := hPS.trans sdiff_subset
  have hPD : Disjoint P d := disjoint_left.mpr fun x hx hy=>(mem_sdiff.mp (hPS hx)).2 hy
  refine ⟨P,⟨hPD,?_⟩,hPc⟩
  intro s hs
  apply mem_patternFamily.mpr
  refine ⟨union_subset hPX (hs.trans hd),P,subset_union_left,hPc,S\P,?_,?_,H⟩
  · intro y hy
    obtain ⟨hys,hyp⟩:=mem_sdiff.mp hy
    obtain ⟨hyX,hyd⟩:=mem_sdiff.mp hys
    exact mem_sdiff.mpr ⟨hyX,by simp [hyp,notMem_mono hs hyd]⟩
  · rw [card_sdiff_of_subset hPS,hSc,hPc]

def sourceModel (X : Finset α) (t l : ℕ) : Fam α :=
  compl X (patternFamily X l (t-l))
lemma compl_compl_eq {X : Finset α} {U : Fam α} (h : On X U) : compl X (compl X U)=U := by
  ext a
  simp only [mem_compl,not_and,not_not]
  constructor
  · rintro ⟨ha,H⟩
    exact H ha
  · intro hU
    exact ⟨mem_powerset.mp (h hU),fun _=>hU⟩

lemma sourceModel_on (X : Finset α) (t l : ℕ) : On X (sourceModel X t l) := compl_on _ _
lemma sourceModel_avoid (X : Finset α) (t l : ℕ) (ht : t≤X.card) (hl : l≤t) :
    Avoid X (sourceModel X t l) t l := by
  apply avoid_of_cubes (sourceModel_on X t l)
  rw [sourceModel,compl_compl_eq (pattern_on X l (t-l))]
  exact pattern_top X t l ht hl

lemma sourceModel_card (X : Finset α) (t l : ℕ) (ht : t≤X.card) (hl : l≤t) :
    (sourceModel X t l).card=(short X t).card := by
  have H := card_compl_add (pattern_on X l (t-l))
  have E := pattern_card X l (t-l)
  rw [Nat.add_sub_of_le hl,card_large_small X t ht] at E
  have H' := card_small_add_short X t ht
  change (sourceModel X t l).card+(patternFamily X l (t-l)).card=X.powerset.card at H
  omega

/-- Literal maximum, not merely inclusion-maximal, among level-trace avoiding families. -/
def Maximum (X : Finset α) (F : Fam α) (t l : ℕ) : Prop :=
  On X F ∧ Avoid X F t l ∧ ∀ G : Fam α,On X G → Avoid X G t l → G.card≤F.card

lemma maximum_iff_card {X : Finset α} {F : Fam α} {t l : ℕ} (ht : t≤X.card) (hl : l≤t) :
    Maximum X F t l ↔ On X F ∧ Avoid X F t l ∧ F.card=(short X t).card := by
  constructor
  · rintro ⟨hF,h,hM⟩
    have H := hM (sourceModel X t l) (sourceModel_on X t l) (sourceModel_avoid X t l ht hl)
    rw [sourceModel_card X t l ht hl] at H
    exact ⟨hF,h,le_antisymm (avoid_bound hF ht h) H⟩
  · rintro ⟨hF,h,hc⟩
    exact ⟨hF,h,fun G hG hGa=>(avoid_bound hG ht hGa).trans_eq hc.symm⟩

lemma sourceModel_maximum (X : Finset α) (t l : ℕ) (ht : t≤X.card) (hl : l≤t) :
    Maximum X (sourceModel X t l) t l := (maximum_iff_card ht hl).mpr
      ⟨sourceModel_on X t l,sourceModel_avoid X t l ht hl,sourceModel_card X t l ht hl⟩

#print axioms sourceModel_maximum
#print axioms maximum_iff_card
end
end FQ
