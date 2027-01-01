import Witness
open Finset
open scoped BigOperators Classical
namespace FQ
noncomputable section
variable {α : Type*} [LinearOrder α]

def prefixOnes (a : Finset α) (c : α) : Finset α := a.filter fun x=>x≤c
def suffixZeros (X a : Finset α) (c : α) : Finset α := (X\a).filter fun y=>c<y

/-- Literal cut at the l-th one in the original construction.
The two endpoint families are treated by the same membership convention. -/
def printedModel (X : Finset α) (t l : ℕ) : Fam α :=
  X.powerset.filter fun a=>
    if l=0 then (X\a).card<t
    else a.card<l ∨ ∃ c∈a,(prefixOnes a c).card=l ∧ (suffixZeros X a c).card<t-l

lemma prefix_exists (a : Finset α) (l : ℕ) (hl : 0<l) (ha : l≤a.card) :
    ∃ c∈a,(prefixOnes a c).card=l := by
  obtain ⟨P,hP,hPc,H⟩:=ordered_cut a l ha
  have hn : P.Nonempty := card_pos.mp (by omega)
  let c:=P.max' hn
  have hc : c∈P := max'_mem _ _
  have E : P=prefixOnes a c := by
    ext x
    simp only [prefixOnes,mem_filter]
    constructor
    · intro hx
      exact ⟨hP hx,le_max' _ _ hx⟩
    · rintro ⟨hxa,hxc⟩
      by_contra h
      exact (not_lt_of_ge hxc) (H c hc x (mem_sdiff.mpr ⟨hxa,h⟩))
  exact ⟨c,hP hc,E ▸ hPc⟩

lemma pattern_at_cut (X a : Finset α) (c : α) (l q : ℕ)
    (hc : c∈a) (hPc : (prefixOnes a c).card=l) :
    Pattern X a l q ↔ q≤(suffixZeros X a c).card := by
  constructor
  · rintro ⟨P,hP,hPcard,Q,hQ,hQcard,H⟩
    have hQ' : Q⊆suffixZeros X a c := by
      intro y hy
      apply mem_filter.mpr
      refine ⟨hQ hy,?_⟩
      by_contra! h
      have HP' : P⊆prefixOnes a c := fun x hx=>mem_filter.mpr ⟨hP hx,(H x hx y hy).le.trans h⟩
      have E : P=prefixOnes a c := eq_of_subset_of_card_le HP' (by rw [hPc,hPcard])
      have hcP : c∈P := E.symm ▸ mem_filter.mpr ⟨hc,le_rfl⟩
      exact (not_lt_of_ge h) (H c hcP y hy)
    exact hQcard ▸ card_le_card hQ'
  · intro h
    obtain ⟨Q,hQ,hQc⟩:=exists_subset_card_eq h
    refine ⟨prefixOnes a c,filter_subset _ _,hPc,Q,?_,hQc,?_⟩
    · exact hQ.trans (filter_subset _ _)
    · intro x hx y hy
      exact ((mem_filter.mp hx).2).trans_lt ((mem_filter.mp (hQ hy)).2)

lemma not_pattern_cut (X a : Finset α) (t l : ℕ) :
    ¬Pattern X a l (t-l) ↔
      (if l=0 then (X\a).card<t else a.card<l ∨ ∃ c∈a,(prefixOnes a c).card=l ∧ (suffixZeros X a c).card<t-l) := by
  by_cases hl : l=0
  · subst l
    simp [pattern_zero,not_le]
  · rw [if_neg hl]
    by_cases h : a.card<l
    · have hnot : ¬Pattern X a l (t-l) := by
        rintro ⟨P,hP,hPc,-⟩
        have H:=card_le_card hP
        omega
      simp [h,hnot]
    · have hle : l≤a.card := le_of_not_gt h
      obtain ⟨c,hc,hPc⟩:=prefix_exists a l (Nat.pos_of_ne_zero hl) hle
      constructor
      · intro H
        exact Or.inr ⟨c,hc,hPc,lt_of_not_ge (fun hh=>H ((pattern_at_cut X a c l (t-l) hc hPc).mpr hh))⟩
      · rintro (hn|⟨d,hd,hPd,hZ⟩)
        · exact False.elim (h hn)
        · intro H
          exact (not_le_of_gt hZ) ((pattern_at_cut X a d l (t-l) hd hPd).mp H)

theorem sourceModel_eq_printed (X : Finset α) (t l : ℕ) :
    sourceModel X t l=printedModel X t l := by
  ext a
  simp only [sourceModel,mem_compl,mem_patternFamily,printedModel,mem_filter,mem_powerset]
  constructor
  · rintro ⟨hA,H⟩
    exact ⟨hA,(not_pattern_cut X a t l).mp (fun h=>H ⟨hA,h⟩)⟩
  · rintro ⟨hA,H⟩
    exact ⟨hA,fun h=>(not_pattern_cut X a t l).mpr H h.2⟩

#print axioms sourceModel_eq_printed
end
end FQ
