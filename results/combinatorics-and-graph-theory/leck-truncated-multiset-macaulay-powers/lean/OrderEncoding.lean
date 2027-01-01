import Macaulay
import Mathlib.Order.Basic
open Finset
namespace Leck
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Initial segment using a genuine auxiliary linear order, separate from
the poset relation rel (which need not be total). -/
def OrderInitial [LinearOrder α] (rank : α→ℕ) (r : ℕ) (I : Finset α) : Prop :=
  I ⊆ level rank r ∧ ∀ x∈level rank r, ∀ y∈I, x≤y → x∈I

/-- Literal finite-order formulation of Leck's conditions (2),(3), using
the unique initial segment of the same size by an existential witness. -/
def OrderedMacaulay (rank : α→ℕ) (rel : α→α→Prop) : Prop :=
  ∃ O : LinearOrder α, ∀ r (A : Finset α), A⊆level rank (r+1) →
    ∃ I, @OrderInitial α _ O rank (r+1) I ∧ I.card=A.card ∧
      @OrderInitial α _ O rank r (lower rank rel r I) ∧
      (lower rank rel r I).card≤(lower rank rel r A).card

/-- Code an arbitrary auxiliary total order by the size of its lower segment. -/
def orderCode [LinearOrder α] (x : α) : ℕ := (univ.filter (fun y => y≤x)).card
lemma orderCode_le_iff [LinearOrder α] {x y : α} : orderCode x≤orderCode y ↔ x≤y := by
  constructor
  · intro h
    by_contra hn
    have H : y≤x := le_of_lt (lt_of_not_ge hn)
    have hsub : (univ.filter (fun z : α => z≤y))⊆(univ.filter (fun z : α => z≤x)) :=
      fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2.trans H⟩
    have he := eq_of_subset_of_card_le hsub h
    have hx : x∈(univ.filter (fun z : α => z≤x)) := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
    rw [← he] at hx
    exact hn (mem_filter.mp hx).2
  · intro h
    exact card_le_card (fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2.trans h⟩)
lemma orderCode_injective [LinearOrder α] : Function.Injective (orderCode (α:=α)) := by
  intro x y h
  exact le_antisymm (orderCode_le_iff.mp h.le) (orderCode_le_iff.mp h.ge)
lemma orderInit_iff [LinearOrder α] {rank : α→ℕ} {r : ℕ} {I : Finset α} :
    OrderInitial rank r I ↔ Initial rank orderCode r I := by
  unfold OrderInitial Initial
  simp only [orderCode_le_iff]

/-- No ordering is lost by the natural-code definition; it is exactly
equivalent to existence of a genuine auxiliary linear order. -/
theorem ordered_macaulay_iff (rank : α→ℕ) (rel : α→α→Prop) :
    OrderedMacaulay rank rel ↔ Macaulay rank rel := by
  constructor
  · rintro ⟨O,hO⟩
    letI : LinearOrder α := O
    refine ⟨orderCode,orderCode_injective,?_⟩
    intro r A hA
    obtain ⟨I,hI,hIc,hL,hmin⟩ := hO r A hA
    exact ⟨I,orderInit_iff.mp hI,hIc,orderInit_iff.mp hL,hmin⟩
  · rintro ⟨key,hkey,hM⟩
    letI O : LinearOrder α := LinearOrder.lift' key hkey
    refine ⟨O,?_⟩
    intro r A hA
    obtain ⟨I,hI,hIc,hL,hmin⟩ := hM r A hA
    exact ⟨I,hI,hIc,hL,hmin⟩
#print axioms ordered_macaulay_iff
end
end Leck
