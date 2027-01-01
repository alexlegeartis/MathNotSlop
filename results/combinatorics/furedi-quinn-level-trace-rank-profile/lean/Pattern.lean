import Trace
import Mathlib.Data.Finset.Max
open Finset
open scoped BigOperators Classical
namespace FQ
noncomputable section
variable {α : Type*} [LinearOrder α]

/-- Contains the ordered pattern of p ones followed by q zeros in X. -/
def Pattern (X a : Finset α) (p q : ℕ) : Prop :=
  ∃ P⊆a,P.card=p ∧ ∃ Q⊆X\a,Q.card=q ∧ ∀ x∈P,∀ y∈Q,x<y
def patternFamily (X : Finset α) (p q : ℕ) : Fam α :=
  X.powerset.filter fun a=>Pattern X a p q
@[simp] lemma mem_patternFamily {X a : Finset α} {p q : ℕ} :
    a∈patternFamily X p q ↔ a⊆X ∧ Pattern X a p q := by simp [patternFamily]
lemma pattern_on (X : Finset α) (p q : ℕ) : On X (patternFamily X p q) :=
  filter_subset _ _

lemma pattern_zero (X a : Finset α) (q : ℕ) :
    Pattern X a 0 q ↔ q≤(X\a).card := by
  constructor
  · rintro ⟨P,hP,hPc,Q,hQ,hQc,-⟩
    exact hQc ▸ (card_le_card hQ)
  · intro h
    obtain ⟨Q,hQ,hQc⟩:=exists_subset_card_eq h
    exact ⟨∅,empty_subset _,rfl,Q,hQ,hQc,by simp⟩

lemma pattern_zero_card (X : Finset α) (q : ℕ) :
    (patternFamily X 0 q).card=(large X q).card := by
  have E : (large X q).image (fun a=>X\a)=patternFamily X 0 q := by
    ext d
    constructor
    · intro hd
      obtain ⟨a,ha,rfl⟩:=mem_image.mp hd
      obtain ⟨haX,hq⟩:=mem_filter.mp ha
      have haX': a⊆X:=mem_powerset.mp haX
      exact mem_patternFamily.mpr ⟨sdiff_subset,(pattern_zero X (X\a) q).mpr (by rwa [Finset.sdiff_sdiff_eq_self haX'])⟩
    · intro hd
      obtain ⟨hdX,hd'⟩:=mem_patternFamily.mp hd
      exact mem_image.mpr ⟨X\d,mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,(pattern_zero X d q).mp hd'⟩,Finset.sdiff_sdiff_eq_self hdX⟩
  rw [← E,card_image_of_injOn]
  intro a ha b hb he
  have haX:=mem_powerset.mp (mem_filter.mp ha).1
  have hbX:=mem_powerset.mp (mem_filter.mp hb).1
  have H := congrArg (fun c : Finset α=>X\c) he
  change X\(X\a)=X\(X\b) at H
  rwa [Finset.sdiff_sdiff_eq_self haX,Finset.sdiff_sdiff_eq_self hbX] at H

lemma pattern_absent {X a : Finset α} {x : α} (ha : a⊆X)
    (hx : x∉X) (hm : ∀ y∈X,x<y) (p q : ℕ) :
    Pattern (insert x X) a (p+1) q ↔ Pattern X a (p+1) q := by
  constructor
  · rintro ⟨P,hP,hPc,Q,hQ,hQc,H⟩
    have Hn : P.Nonempty := card_pos.mp (by omega)
    obtain ⟨u,hu⟩:=Hn
    have hxQ : x∉Q := fun h=> (not_lt_of_ge (hm u (ha (hP hu))).le) (H u hu x h)
    refine ⟨P,hP,hPc,Q,?_,hQc,H⟩
    intro y hy
    obtain ⟨hyi,hyA⟩:=mem_sdiff.mp (hQ hy)
    exact mem_sdiff.mpr ⟨(mem_insert.mp hyi).resolve_left (fun H=>hxQ (H ▸ hy)),hyA⟩
  · rintro ⟨P,hP,hPc,Q,hQ,hQc,H⟩
    refine ⟨P,hP,hPc,Q,?_,hQc,H⟩
    intro y hy
    exact mem_sdiff.mpr ⟨mem_insert_of_mem ((mem_sdiff.mp (hQ hy)).1),(mem_sdiff.mp (hQ hy)).2⟩

lemma pattern_present {X a : Finset α} {x : α} (ha : a⊆X)
    (hx : x∉X) (hm : ∀ y∈X,x<y) (p q : ℕ) :
    Pattern (insert x X) (insert x a) (p+1) q ↔ Pattern X a p q := by
  constructor
  · rintro ⟨P,hP,hPc,Q,hQ,hQc,H⟩
    have hPe : p≤(P.erase x).card := by
      by_cases h : x∈P
      · rw [card_erase_of_mem h,hPc]; simp
      · rw [erase_eq_of_notMem h,hPc]; omega
    obtain ⟨A,hAP,hAc⟩:=exists_subset_card_eq hPe
    have hAa : A⊆a := by
      intro y hy
      obtain ⟨hne,hyP⟩:=mem_erase.mp (hAP hy)
      exact (mem_insert.mp (hP hyP)).resolve_left hne
    have hQ' : Q⊆X\a := by
      intro y hy
      obtain ⟨hyi,hyn⟩:=mem_sdiff.mp (hQ hy)
      simp only [mem_insert,not_or] at hyn
      exact mem_sdiff.mpr ⟨(mem_insert.mp hyi).resolve_left hyn.1,hyn.2⟩
    exact ⟨A,hAa,hAc,Q,hQ',hQc,fun y hy z hz=>H y (mem_erase.mp (hAP hy)).2 z hz⟩
  · rintro ⟨P,hP,hPc,Q,hQ,hQc,H⟩
    have hxP := notMem_mono (hP.trans ha) hx
    refine ⟨insert x P,insert_subset_insert _ hP,by rw [card_insert_of_notMem hxP,hPc],Q,?_,hQc,?_⟩
    · intro y hy
      obtain ⟨hyX,hyA⟩:=mem_sdiff.mp (hQ hy)
      exact mem_sdiff.mpr ⟨mem_insert_of_mem hyX,by simp [hyA,show y≠x from fun E=>hx (E ▸ hyX)]⟩
    · intro y hy z hz
      rcases mem_insert.mp hy with rfl|hy
      · exact hm z (mem_sdiff.mp (hQ hz)).1
      · exact H y hy z hz

lemma pattern_slice0 (X : Finset α) (x : α) (hm : ∀ y∈X,x<y) (p q : ℕ) :
    slice0 (patternFamily (insert x X) (p+1) q) x=patternFamily X (p+1) q := by
  have hx : x∉X := fun h=>lt_irrefl _ (hm x h)
  ext a
  simp only [mem_slice0,mem_patternFamily]
  constructor
  · rintro ⟨⟨ha,H⟩,hxa⟩
    have haX := (subset_insert_iff_of_notMem hxa).mp ha
    exact ⟨haX,(pattern_absent haX hx hm p q).mp H⟩
  · rintro ⟨ha,H⟩
    exact ⟨⟨ha.trans (subset_insert _ _),(pattern_absent ha hx hm p q).mpr H⟩,notMem_mono ha hx⟩
lemma pattern_slice1 (X : Finset α) (x : α) (hm : ∀ y∈X,x<y) (p q : ℕ) :
    slice1 (patternFamily (insert x X) (p+1) q) x=patternFamily X p q := by
  have hx : x∉X := fun h=>lt_irrefl _ (hm x h)
  ext a
  simp only [mem_slice1,mem_patternFamily]
  constructor
  · rintro ⟨⟨ha,H⟩,hxa⟩
    have haX := (insert_subset_insert_iff hxa).mp ha
    exact ⟨haX,(pattern_present haX hx hm p q).mp H⟩
  · rintro ⟨ha,H⟩
    exact ⟨⟨insert_subset_insert _ ha,(pattern_present ha hx hm p q).mpr H⟩,notMem_mono ha hx⟩

lemma large_slice0 (X : Finset α) (x : α) (hx : x∉X) (t : ℕ) :
    slice0 (large (insert x X) t) x=large X t := by
  ext a
  simp only [mem_slice0,large,mem_filter,mem_powerset]
  constructor
  · rintro ⟨⟨ha,H⟩,hxa⟩
    exact ⟨(subset_insert_iff_of_notMem hxa).mp ha,H⟩
  · rintro ⟨ha,H⟩
    exact ⟨⟨ha.trans (subset_insert _ _),H⟩,notMem_mono ha hx⟩
lemma large_slice1 (X : Finset α) (x : α) (hx : x∉X) (t : ℕ) :
    slice1 (large (insert x X) (t+1)) x=large X t := by
  ext a
  simp only [mem_slice1,large,mem_filter,mem_powerset]
  constructor
  · rintro ⟨⟨ha,H⟩,hxa⟩
    rw [card_insert_of_notMem hxa] at H
    exact ⟨(insert_subset_insert_iff hxa).mp ha,by omega⟩
  · rintro ⟨ha,H⟩
    have hxa:=notMem_mono ha hx
    exact ⟨⟨insert_subset_insert _ ha,by rw [card_insert_of_notMem hxa]; omega⟩,hxa⟩

lemma pattern_card (X : Finset α) (p q : ℕ) :
    (patternFamily X p q).card=(large X (p+q)).card := by
  induction X using Finset.induction_on_min generalizing p q with
  | empty =>
    cases p with
    | zero => simpa using pattern_zero_card (∅ : Finset α) q
    | succ p =>
      have E : patternFamily (∅ : Finset α) (p+1) q=∅ := by
        ext a
        simp only [mem_patternFamily,subset_empty,notMem_empty,iff_false]
        rintro ⟨rfl,P,hP,hPc,-⟩
        rw [subset_empty.mp hP,card_empty] at hPc
        omega
      have L : large (∅ : Finset α) (p+1+q)=∅ := by
        ext a
        simp only [large,mem_filter,mem_powerset,notMem_empty,iff_false]
        rintro ⟨ha,hc⟩
        rw [subset_empty.mp ha,card_empty] at hc
        omega
      rw [E,L]
  | insert x X hm ih =>
    cases p with
    | zero => simpa using pattern_zero_card (insert x X) q
    | succ p =>
      have hx : x∉X := fun h=>lt_irrefl _ (hm x h)
      rw [← card_memberSubfamily_add_card_nonMemberSubfamily x (patternFamily (insert x X) (p+1) q),
          ← card_memberSubfamily_add_card_nonMemberSubfamily x (large (insert x X) (p+1+q))]
      change (slice1 (patternFamily (insert x X) (p+1) q) x).card+
        (slice0 (patternFamily (insert x X) (p+1) q) x).card =
        (slice1 (large (insert x X) (p+1+q)) x).card+
        (slice0 (large (insert x X) (p+1+q)) x).card
      rw [pattern_slice0 X x hm p q,pattern_slice1 X x hm p q,large_slice0 X x hx]
      have E : p+1+q=p+q+1 := by omega
      rw [E,large_slice1 X x hx,ih p q,ih (p+1) q,E]

#print axioms pattern_card
end
end FQ
