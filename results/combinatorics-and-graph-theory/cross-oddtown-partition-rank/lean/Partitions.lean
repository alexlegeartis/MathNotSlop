import Prime
import Mathlib.Order.Partition.Finpartition

open scoped BigOperators
open Finset Matrix
namespace CrossOddtown

abbrev Part (k : ℕ) := Finpartition (Finset.univ : Finset (Fin k))
noncomputable def equalityPart {k m : ℕ} (i : Fin k → Fin m) : Part k := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker i)

theorem mem_equalityPart {k m : ℕ} (i : Fin k → Fin m) (a b : Fin k) :
    b ∈ (equalityPart i).part a ↔ i a = i b := by
  classical
  exact Finpartition.mem_part_ofSetoid_iff_rel (s := Setoid.ker i)

theorem part_refines_iff {k : ℕ} (P Q : Part k) :
    P ≤ Q ↔ ∀ a b, b ∈ P.part a → b ∈ Q.part a := by
  constructor
  · intro h a b hb
    obtain ⟨B,hB,hsub⟩ := h (P.part_mem.mpr (mem_univ a))
    have ha : a ∈ B := hsub (P.mem_part (mem_univ a))
    rw [Q.part_eq_of_mem hB ha]
    exact hsub hb
  · intro H B hB
    obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hB
    exact ⟨Q.part a,Q.part_mem.mpr (mem_univ _),fun b hb => H a b (by rwa [P.part_eq_of_mem hB ha])⟩

theorem part_eq_iff {k : ℕ} (P Q : Part k) :
    P = Q ↔ ∀ a b, b ∈ P.part a ↔ b ∈ Q.part a := by
  constructor
  · rintro rfl; simp
  · intro H
    exact le_antisymm ((part_refines_iff _ _).mpr fun a b => (H a b).mp)
      ((part_refines_iff _ _).mpr fun a b => (H a b).mpr)

theorem refines_equality_iff {k m : ℕ} (P : Part k) (i : Fin k → Fin m) :
    P ≤ equalityPart i ↔ ∀ a b, b ∈ P.part a → i a = i b := by
  simp [part_refines_iff, mem_equalityPart]

def nonBlocks {k : ℕ} (P : Part k) : Finset (Finset (Fin k)) :=
  P.parts.filter (fun B => 2 ≤ B.card)

abbrev NB {k : ℕ} (P : Part k) := {B // B ∈ nonBlocks P}
abbrev PB {k : ℕ} (P : Part k) := {B // B ∈ P.parts}
def bcount {k : ℕ} (P : Part k) : ℕ := (nonBlocks P).card
def nRoles {k : ℕ} (P : Part k) : ℕ := ∑ B ∈ nonBlocks P, B.card

theorem nb_card {k : ℕ} (P : Part k) : Fintype.card (NB P) = bcount P := by
  simp [NB,bcount]

theorem pb_card {k : ℕ} (P : Part k) : Fintype.card (PB P) = P.parts.card := by simp [PB]

theorem nb_mem {k : ℕ} {P : Part k} (h : NB P) : h.1 ∈ P.parts :=
  (mem_filter.mp h.2).1
theorem nb_large {k : ℕ} {P : Part k} (h : NB P) : 2 ≤ h.1.card :=
  (mem_filter.mp h.2).2

def pbPart {k : ℕ} (P : Part k) (a : Fin k) : PB P :=
  ⟨P.part a, P.part_mem.mpr (mem_univ _)⟩

noncomputable def rep {k : ℕ} {P : Part k} (h : NB P) : Fin k :=
  Classical.choose (P.nonempty_of_mem_parts (nb_mem h))

theorem rep_mem {k : ℕ} {P : Part k} (h : NB P) : rep h ∈ h.1 :=
  Classical.choose_spec (P.nonempty_of_mem_parts (nb_mem h))

theorem part_rep {k : ℕ} {P : Part k} (h : NB P) : P.part (rep h) = h.1 :=
  P.part_eq_of_mem (nb_mem h) (rep_mem h)

theorem nb_eq_of_part {k : ℕ} {P : Part k} (h : NB P) (a : Fin k)
    (ha : P.part a = h.1) : 2 ≤ (P.part a).card := by rw [ha]; exact nb_large h

theorem card_part_pos {k : ℕ} (P : Part k) (a : Fin k) : 0 < (P.part a).card :=
  card_pos.mpr ⟨a, P.mem_part (mem_univ a)⟩

theorem part_singleton {k : ℕ} (P : Part k) (a : Fin k) (ha : ¬2 ≤ (P.part a).card) :
    P.part a = {a} := by
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨P.mem_part (mem_univ a), ?_⟩
  intro b hb
  by_contra hn
  have hh : ({a,b} : Finset (Fin k)) ⊆ P.part a := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with hxa | hxb
    · rw [hxa]; exact P.mem_part (mem_univ a)
    · rw [hxb]; exact hb
  have hc := card_le_card hh
  rw [card_pair (Ne.symm hn)] at hc
  exact ha hc

theorem part_eq_of_related {k : ℕ} {P : Part k} {a b : Fin k} (h : b ∈ P.part a) :
    P.part b = P.part a :=
  P.part_eq_of_mem (P.part_mem.mpr (mem_univ a)) h

-- Abstract finite poset zeta inversion (using classical filters).
section Zeta
variable {α F : Type*} [Fintype α] [DecidableEq α] [PartialOrder α] [Field F]

noncomputable def lowerSet (a : α) : Finset α := by classical exact Finset.univ.filter (fun b => b ≤ a)
noncomputable def strictSet (a : α) : Finset α := by classical exact Finset.univ.filter (fun b => b < a)

@[simp] theorem mem_lowerSet (a b : α) : b ∈ lowerSet a ↔ b ≤ a := by classical simp [lowerSet]
@[simp] theorem mem_strictSet (a b : α) : b ∈ strictSet a ↔ b < a := by classical simp [strictSet]

theorem lowerSet_insert (a : α) : lowerSet a = insert a (strictSet a) := by
  classical
  ext x
  simp [le_iff_lt_or_eq, or_comm]

noncomputable def zetaCoeff (f : α → F) : α → F := by
  classical
  exact (Finite.wellFounded_of_trans_of_irrefl (r := (· < ·))).fix
    fun a g => f a - ∑ b ∈ (strictSet a).attach, g b.1 ((mem_strictSet a b.1).mp b.2)

theorem zetaCoeff_eq (f : α → F) (a : α) :
    zetaCoeff f a = f a - ∑ b ∈ strictSet a, zetaCoeff f b := by
  classical
  unfold zetaCoeff
  rw [WellFounded.fix_eq]
  rw [Finset.sum_attach]

theorem zeta_sum (f : α → F) (a : α) :
    f a = ∑ b ∈ lowerSet a, zetaCoeff f b := by
  classical
  rw [lowerSet_insert, sum_insert (by simp), zetaCoeff_eq]
  ring

theorem zeta_unique (f c : α → F)
    (h : ∀ a, f a = ∑ b ∈ lowerSet a, c b) :
    c = zetaCoeff f := by
  funext a
  refine (Finite.wellFounded_of_trans_of_irrefl (r := (· < ·))).induction (C := fun a => c a = zetaCoeff f a) a ?_
  intro a ih
  classical
  have ha := h a
  rw [lowerSet_insert, sum_insert (by simp)] at ha
  rw [zetaCoeff_eq, ha]
  have hh : ∑ b ∈ strictSet a, c b = ∑ b ∈ strictSet a, zetaCoeff f b :=
    sum_congr rfl fun b hb => ih b ((mem_strictSet a b).mp hb)
  rw [hh]
  ring

end Zeta

def ZetaExpansion {k : ℕ} {F : Type*} [Field F] (f c : Part k → F) : Prop :=
  ∀ P, f P = ∑ Q ∈ lowerSet P, c Q

noncomputable def coeff {k : ℕ} {F : Type*} [Field F] (f : Part k → F) : Part k → F := zetaCoeff f

theorem coeff_expansion {k : ℕ} {F : Type*} [Field F] (f : Part k → F) :
    ZetaExpansion f (coeff f) := by
  intro P
  exact zeta_sum f P

theorem coeff_unique {k : ℕ} {F : Type*} [Field F] (f c : Part k → F) (H : ZetaExpansion f c) :
    c = coeff f := zeta_unique f c H

end CrossOddtown

