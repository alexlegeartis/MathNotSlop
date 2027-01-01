import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic

open Finset Function
namespace Christensen

/-- Canonical minimum representatives of all blocks of a partition of Fin n. -/
def Canonical {n : ℕ} (f : Fin n → Fin n) : Prop :=
  ∀ i, f i ≤ i ∧ f (f i) = f i

instance {n : ℕ} : DecidablePred (@Canonical n) := fun f =>
  inferInstanceAs (Decidable (∀ i, f i ≤ i ∧ f (f i) = f i))

abbrev Part (n : ℕ) := {f : Fin n → Fin n // Canonical f}

def Same {n : ℕ} (P : Part n) (i j : Fin n) : Prop := P.1 i = P.1 j
instance {n : ℕ} (P : Part n) : DecidableRel (Same P) := fun i j =>
  inferInstanceAs (Decidable (P.1 i = P.1 j))

lemma same_refl {n : ℕ} (P : Part n) (i : Fin n) : Same P i i := rfl
lemma same_symm {n : ℕ} {P : Part n} {i j : Fin n} (h : Same P i j) :
    Same P j i := h.symm
lemma same_trans {n : ℕ} {P : Part n} {i j k : Fin n}
    (h : Same P i j) (h' : Same P j k) : Same P i k := h.trans h'

theorem part_ext {n : ℕ} {P Q : Part n}
    (h : ∀ i j, Same P i j ↔ Same Q i j) : P = Q := by
  apply Subtype.ext
  funext i
  have hp : Same P (P.1 i) i := (P.2 i).2
  have hq : Same Q (Q.1 i) i := (Q.2 i).2
  have h1 := (h (P.1 i) i).mp hp
  have h2 := (h (Q.1 i) i).mpr hq
  unfold Same at *
  apply le_antisymm
  · rw [← h2]; exact (P.2 (Q.1 i)).1
  · rw [← h1]; exact (Q.2 (P.1 i)).1

def fibre {n : ℕ} {α : Type*} [DecidableEq α] (f : Fin n→α) (i : Fin n) : Finset (Fin n) :=
  univ.filter (fun j => f j = f i)

theorem fibre_nonempty {n : ℕ} {α : Type*} [DecidableEq α] (f : Fin n→α) (i : Fin n) :
    (fibre f i).Nonempty := ⟨i, by simp [fibre]⟩

def rep {n : ℕ} {α : Type*} [DecidableEq α] (f : Fin n→α) (i : Fin n) : Fin n :=
  (fibre f i).min' (fibre_nonempty f i)

theorem rep_label {n : ℕ} {α : Type*} [DecidableEq α] (f : Fin n→α) (i : Fin n) :
    f (rep f i) = f i := by
  have h := Finset.min'_mem (fibre f i) (fibre_nonempty f i)
  simpa [fibre,rep] using h

theorem rep_eq_iff {n : ℕ} {α : Type*} [DecidableEq α] (f : Fin n→α) (i j : Fin n) :
    rep f i = rep f j ↔ f i = f j := by
  constructor
  · intro h
    rw [← rep_label f i,← rep_label f j,h]
  · intro h
    have hh : fibre f i = fibre f j := by simp [fibre,h]
    unfold rep
    congr

def fromLabel {n : ℕ} {α : Type*} [DecidableEq α] (f : Fin n→α) : Part n :=
  ⟨rep f,fun i => ⟨Finset.min'_le _ _ (by simp [fibre]),
    (rep_eq_iff f (rep f i) i).mpr (rep_label f i)⟩⟩

@[simp] theorem fromLabel_same {n : ℕ} {α : Type*} [DecidableEq α]
    (f : Fin n→α) (i j : Fin n) :
    Same (fromLabel f) i j ↔ f i = f j := rep_eq_iff f i j

/-- Standard induced ordered subpartition, expressed by equivalence of block
    membership on an increasing subsequence. -/
def Contains {k n : ℕ} (P : Part n) (Q : Part k) : Prop :=
  ∃ e : Fin k → Fin n, StrictMono e ∧ ∀ i j, Same P (e i) (e j) ↔ Same Q i j

theorem contains_same_size {n : ℕ} (P Q : Part n) :
    Contains P Q ↔ P = Q := by
  constructor
  · rintro ⟨f,hf,h⟩
    rw [hf.eq_id] at h
    exact part_ext h
  · rintro rfl
    exact ⟨id,strictMono_id,fun _ _ => Iff.rfl⟩

/-- An increasing subsequence with just one missing point is the standard
    enumeration of the complement of that point. -/
theorem one_deletion {k : ℕ} (f : Fin k→Fin (k+1)) (hf : StrictMono f) :
    ∃ p : Fin (k+1), f = p.succAbove := by
  have hn : ∃ p : Fin (k+1), ∀ i, f i ≠ p := by
    by_contra! h
    have hh := Fintype.card_le_of_surjective f h
    simp at hh
  obtain ⟨p,hp⟩ := hn
  let g : Fin k→Fin k := fun i => Classical.choose (Fin.exists_succAbove_eq (hp i))
  have hg (i : Fin k) : p.succAbove (g i) = f i := Classical.choose_spec (Fin.exists_succAbove_eq (hp i))
  have hmono : StrictMono g := by
    intro i j hij
    apply (Fin.strictMono_succAbove p).lt_iff_lt.mp
    rw [hg,hg]
    exact hf hij
  have heq : g = id := hmono.eq_id
  refine ⟨p,?_⟩
  funext i
  simpa [heq] using (hg i).symm

theorem contains_delete {k : ℕ} (P : Part (k+1)) (Q : Part k) :
    Contains P Q ↔ ∃ p : Fin (k+1), ∀ i j, Same P (p.succAbove i) (p.succAbove j) ↔ Same Q i j := by
  constructor
  · rintro ⟨f,hf,h⟩
    obtain ⟨p,rfl⟩ := one_deletion f hf
    exact ⟨p,h⟩
  · rintro ⟨p,h⟩
    exact ⟨p.succAbove,Fin.strictMono_succAbove p,h⟩

noncomputable def avoid {k l n : ℕ} (Q : Part k) (R : Part l) : Finset (Part n) := by
  classical
  exact univ.filter (fun P => ¬Contains P Q ∧ ¬Contains P R)

noncomputable def hosts {k n : ℕ} (Q : Part k) : Finset (Part n) := by
  classical
  exact univ.filter (fun P => Contains P Q)

/-- Bell number as cardinality of the set of all partitions, not a count of
    noncanonical label words. -/
def bell (n : ℕ) : ℕ := Fintype.card (Part n)

theorem mem_hosts {k n : ℕ} (Q : Part k) (P : Part n) :
    P ∈ hosts Q ↔ Contains P Q := by classical simp [hosts]

theorem mem_avoid {k l n : ℕ} (Q : Part k) (R : Part l) (P : Part n) :
    P ∈ avoid Q R ↔ ¬Contains P Q ∧ ¬Contains P R := by classical simp [avoid]

theorem avoid_compl {k l n : ℕ} (Q : Part k) (R : Part l) :
    avoid Q R = ((hosts Q : Finset (Part n)) ∪ hosts R)ᶜ := by
  classical
  ext P
  simp [mem_avoid,mem_hosts,not_or]

end Christensen
