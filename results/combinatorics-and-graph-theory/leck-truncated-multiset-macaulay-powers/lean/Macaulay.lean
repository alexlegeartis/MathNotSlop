import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Push
open Finset
namespace Leck
noncomputable section
local instance : (p : Prop) → Decidable p := Classical.propDecidable
variable {α : Type*} [Fintype α] [DecidableEq α]

def level (rank : α → ℕ) (r : ℕ) : Finset α := univ.filter (fun x => rank x=r)
@[simp] lemma mem_level {rank : α → ℕ} {r : ℕ} {x : α} : x ∈ level rank r ↔ rank x=r := by
  simp [level]

def lower (rank : α → ℕ) (rel : α → α → Prop) (r : ℕ) (A : Finset α) : Finset α :=
  (level rank r).filter (fun x => ∃ y ∈ A, rel x y)
def upper (rank : α → ℕ) (rel : α → α → Prop) (r : ℕ) (x : α) : Finset α :=
  (level rank r).filter (rel x)
@[simp] lemma mem_lower {rank : α → ℕ} {rel : α → α → Prop} {r : ℕ} {A : Finset α} {x : α} :
    x ∈ lower rank rel r A ↔ rank x=r ∧ ∃ y ∈ A, rel x y := by
  classical
  simp [lower]
@[simp] lemma mem_upper {rank : α → ℕ} {rel : α → α → Prop} {r : ℕ} {x y : α} :
    y ∈ upper rank rel r x ↔ rank y=r ∧ rel x y := by
  classical
  simp [upper]
lemma lower_subset (rank : α → ℕ) (rel : α → α → Prop) (r : ℕ) (A : Finset α) :
    lower rank rel r A ⊆ level rank r := fun _ h => mem_level.mpr (mem_lower.mp h).1
lemma upper_subset (rank : α → ℕ) (rel : α → α → Prop) (r : ℕ) (x : α) :
    upper rank rel r x ⊆ level rank r := fun _ h => mem_level.mpr (mem_upper.mp h).1
lemma lower_mono {rank : α → ℕ} {rel : α → α → Prop} {r : ℕ} {A B : Finset α} (hAB : A⊆B) :
    lower rank rel r A ⊆ lower rank rel r B := by
  intro x hx
  obtain ⟨hr,y,hy,hxy⟩ := mem_lower.mp hx
  exact mem_lower.mpr ⟨hr,y,hAB hy,hxy⟩

/-- An injective natural code represents an arbitrary total order on the
finite ground set. Initial segments are taken separately on each rank. -/
def Initial (rank key : α → ℕ) (r : ℕ) (I : Finset α) : Prop :=
  I ⊆ level rank r ∧ ∀ x ∈ level rank r, ∀ y ∈ I, key x ≤ key y → x ∈ I

/-- Leck's p. 2 equivalent conditions (2),(3), expressed by the
size-preserving compression of each rank subset. -/
def MacaulayOrder (rank : α → ℕ) (rel : α → α → Prop) (key : α → ℕ) : Prop :=
  Function.Injective key ∧
  ∀ r (A : Finset α), A ⊆ level rank (r+1) →
    ∃ I, Initial rank key (r+1) I ∧ I.card=A.card ∧
      Initial rank key r (lower rank rel r I) ∧
      (lower rank rel r I).card ≤ (lower rank rel r A).card
def Macaulay (rank : α → ℕ) (rel : α → α → Prop) : Prop :=
  ∃ key : α → ℕ, MacaulayOrder rank rel key

lemma initial_comparable {rank key : α → ℕ} {r : ℕ} {I J : Finset α}
    (hI : Initial rank key r I) (hJ : Initial rank key r J) :
    I ⊆ J ∨ J ⊆ I := by
  classical
  by_cases h : I ⊆ J
  · exact Or.inl h
  · right
    have hex : ∃ x : α, x∈I ∧ x∉J := by
      by_contra hn
      apply h
      intro x hx
      by_contra hxJ
      exact hn ⟨x,hx,hxJ⟩
    obtain ⟨x,hx,hxJ⟩ := hex
    intro y hy
    by_cases hxy : key y ≤ key x
    · exact hI.2 y (hJ.1 hy) x hx hxy
    · exact False.elim (hxJ (hJ.2 x (hI.1 hx) y hy (by omega)))

lemma initial_eq {rank key : α → ℕ} {r : ℕ} {I J : Finset α}
    (hI : Initial rank key r I) (hJ : Initial rank key r J) (hcard : I.card=J.card) : I=J := by
  rcases initial_comparable hI hJ with h|h
  · exact eq_of_subset_of_card_le h hcard.ge
  · exact (eq_of_subset_of_card_le h hcard.le).symm

lemma step_min {rank key : α → ℕ} {rel : α → α → Prop} (hM : MacaulayOrder rank rel key)
    {r : ℕ} {I A : Finset α} (hI : Initial rank key (r+1) I)
    (hA : A ⊆ level rank (r+1)) (hcard : I.card≤A.card) :
    Initial rank key r (lower rank rel r I) ∧
      (lower rank rel r I).card≤(lower rank rel r A).card := by
  obtain ⟨B,hBA,hB⟩ := exists_subset_card_eq hcard
  obtain ⟨J,hJ,hJcard,hJlow,hJmin⟩ := hM.2 r B (hBA.trans hA)
  have he : J=I := initial_eq hJ hI (hJcard.trans hB)
  subst J
  exact ⟨hJlow,hJmin.trans (card_le_card (lower_mono hBA))⟩

/-- A rank model with reflexivity, transitivity, equality at equal rank,
and a one-step predecessor in every nonempty interval. These are subsequently
proved for the actual truncated multiset product. -/
def Ranked (rank : α → ℕ) (rel : α → α → Prop) : Prop :=
  (∀ x, rel x x) ∧
  (∀ {x y z}, rel x y → rel y z → rel x z) ∧
  (∀ {x y}, rel x y → rank x = rank y → x=y) ∧
  ∀ {x y s}, rel x y → rank x ≤ s → rank y=s+1 →
    ∃ z, rank z=s ∧ rel x z ∧ rel z y

lemma lower_same {rank : α → ℕ} {rel : α → α → Prop} (hR : Ranked rank rel)
    {r : ℕ} {A : Finset α} (hA : A⊆level rank r) : lower rank rel r A=A := by
  ext x
  constructor
  · intro hx
    obtain ⟨hr,y,hy,hxy⟩ := mem_lower.mp hx
    rwa [hR.2.2.1 hxy (hr.trans (mem_level.mp (hA hy)).symm)]
  · intro hx
    exact mem_lower.mpr ⟨mem_level.mp (hA hx),x,hx,hR.1 x⟩

lemma lower_comp {rank : α → ℕ} {rel : α → α → Prop} (hR : Ranked rank rel)
    {r s : ℕ} (hrs : r≤s) {A : Finset α} (hA : A⊆level rank (s+1)) :
    lower rank rel r (lower rank rel s A)=lower rank rel r A := by
  ext x
  simp only [mem_lower]
  constructor
  · rintro ⟨hr,z,⟨hs,y,hy,hzy⟩,hxz⟩
    exact ⟨hr,y,hy,hR.2.1 hxz hzy⟩
  · rintro ⟨hr,y,hy,hxy⟩
    obtain ⟨z,hzs,hxz,hzy⟩ := hR.2.2.2 hxy (hr.le.trans hrs) (mem_level.mp (hA hy))
    exact ⟨hr,z,⟨hzs,y,hy,hzy⟩,hxz⟩

/-- Repeated one-step compression preserves minimality and initiality in
any earlier rank. -/
lemma iter_min {rank key : α → ℕ} {rel : α → α → Prop} (hR : Ranked rank rel)
    (hM : MacaulayOrder rank rel key) (r d : ℕ) {I A : Finset α}
    (hI : Initial rank key (r+d) I) (hA : A ⊆ level rank (r+d))
    (hcard : I.card≤A.card) : Initial rank key r (lower rank rel r I) ∧
      (lower rank rel r I).card≤(lower rank rel r A).card := by
  induction d generalizing I A with
  | zero =>
    simp only [Nat.add_zero] at hI hA
    rw [lower_same hR hI.1,lower_same hR hA]
    exact ⟨hI,hcard⟩
  | succ d ih =>
    have hstep := step_min hM hI hA hcard
    have H := ih hstep.1 (lower_subset rank rel (r+d) A) hstep.2
    change Initial rank key r (lower rank rel r (lower rank rel (r+d) I)) ∧
      (lower rank rel r (lower rank rel (r+d) I)).card ≤
        (lower rank rel r (lower rank rel (r+d) A)).card at H
    rwa [lower_comp hR (Nat.le_add_right r d) hI.1,
      lower_comp hR (Nat.le_add_right r d) hA] at H

/-- The last element of rank r minimizes every higher singleton shadow
simultaneously. This is the needed consequence of lower-shadow Macaulay
minimality, proved here by complementation rather than assumed. -/
theorem singleton_minimizer {rank : α → ℕ} {rel : α → α → Prop}
    (hR : Ranked rank rel) (hM : Macaulay rank rel)
    {r : ℕ} (hr : (level rank r).Nonempty) :
    ∃ last : α, rank last=r ∧ ∀ (s : ℕ), r<s → ∀ x : α, rank x=r →
      (upper rank rel s last).card≤(upper rank rel s x).card := by
  classical
  obtain ⟨key,hkey⟩ := hM
  obtain ⟨last,hLast,hMax⟩ := exists_max_image (level rank r) key hr
  refine ⟨last,mem_level.mp hLast,?_⟩
  intro s hrs x hx
  let B := level rank s \ upper rank rel s x
  have hB : B ⊆ level rank s := sdiff_subset
  have hxlow : x ∉ lower rank rel r B := by
    intro h
    obtain ⟨_,y,hy,hxy⟩ := mem_lower.mp h
    exact (mem_sdiff.mp hy).2 (mem_upper.mpr ⟨mem_level.mp (hB hy),hxy⟩)
  obtain ⟨u,hu⟩ : ∃ u : ℕ, s=u+1 := ⟨s-1,by omega⟩
  obtain ⟨I,hI,hIc,_,_⟩ := hkey.2 u B (hu ▸ hB)
  have hcard : I.card≤B.card := hIc.le
  have hI' : Initial rank key s I := hu.symm ▸ hI
  have hs : s=r+(s-r) := by omega
  have H := iter_min hR hkey r (s-r) (hs ▸ hI') (hs ▸ hB) hcard
  have hlastlow : last ∉ lower rank rel r I := by
    intro h
    have hall : lower rank rel r I = level rank r := by
      apply Subset.antisymm H.1.1
      intro z hz
      exact H.1.2 z hz last h (hMax z hz)
    have hle : (level rank r).card ≤ (lower rank rel r B).card := by
      simpa only [hall] using H.2
    have he := eq_of_subset_of_card_le (lower_subset rank rel r B) hle
    exact hxlow (he.symm ▸ mem_level.mpr hx)
  have hsub : I ⊆ level rank s \ upper rank rel s last := by
    intro y hy
    refine mem_sdiff.mpr ⟨hI'.1 hy,fun h => hlastlow ?_⟩
    exact mem_lower.mpr ⟨mem_level.mp hLast,y,hy,(mem_upper.mp h).2⟩
  have hc := card_le_card hsub
  rw [hIc] at hc
  change (level rank s \ upper rank rel s x).card ≤ _ at hc
  rw [card_sdiff_of_subset (upper_subset rank rel s x),card_sdiff_of_subset (upper_subset rank rel s last)] at hc
  have h₁ := card_le_card (upper_subset rank rel s last)
  have h₂ := card_le_card (upper_subset rank rel s x)
  omega

#print axioms singleton_minimizer
end
end Leck
