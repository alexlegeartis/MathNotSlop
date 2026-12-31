import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
namespace StrausWilf

abbrev Cell (A : Type*) := A × A
abbrev Req (A : Type*) := A × A × A
def input {A : Type*} (q : Req A) : Cell A := (q.1,q.2.1)
def output {A : Type*} (q : Req A) : A := q.2.2
def reqLabels {A : Type*} [DecidableEq A] (q : Req A) : Finset A := {q.1,q.2.1,q.2.2}
def inputLabels {A : Type*} [DecidableEq A] (c : Cell A) : Finset A := {c.1,c.2}
def req {A : Type*} (m : Fin 6 → A) (i : Fin 4) : Req A :=
  if i=0 then (m 0,m 1,m 3)
  else if i=1 then (m 1,m 2,m 4)
  else if i=2 then (m 3,m 2,m 5)
  else (m 0,m 4,m 5)
def labels {A : Type*} [DecidableEq A] (m : Fin 6→A) : Finset A := univ.image m
def cells {A : Type*} [DecidableEq A] (m : Fin 6→A) : Finset (Cell A) := univ.image (input ∘ req m)
def cover {A : Type*} [DecidableEq A] (m : Fin 6→A) (S : Finset (Fin 4)) : Finset A :=
  S.biUnion (reqLabels ∘ req m)
def chosenCells {A : Type*} [DecidableEq A] (m : Fin 6→A) (S : Finset (Fin 4)) : Finset (Cell A) :=
  S.image (input ∘ req m)
def Compatible {A : Type*} (m : Fin 6→A) : Prop :=
  ∀ i j : Fin 4, input (req m i)=input (req m j) → output (req m i)=output (req m j)
def MotifBounds {A : Type*} [DecidableEq A] (m : Fin 6→A) : Prop :=
  (labels m).card ≤ (cells m).card + 2 ∧
  (∀ S : Finset (Fin 4), S.Nonempty →
    (labels m).card + (chosenCells m S).card ≤ (cells m).card + (cover m S).card) ∧
  ∀ i : Fin 4, (labels m).card ≤ (cells m).card + (inputLabels (input (req m i))).card

instance compatibleDecidable {A : Type*} [DecidableEq A] (m : Fin 6→A) : Decidable (Compatible m) :=
  inferInstanceAs (Decidable (∀ i j : Fin 4, input (req m i)=input (req m j) →
    output (req m i)=output (req m j)))
instance boundsDecidable {A : Type*} [DecidableEq A] (m : Fin 6→A) : Decidable (MotifBounds m) :=
  inferInstanceAs (Decidable ((labels m).card ≤ (cells m).card + 2 ∧
  (∀ S : Finset (Fin 4), S.Nonempty →
    (labels m).card+(chosenCells m S).card≤(cells m).card+(cover m S).card) ∧
    ∀ i : Fin 4,(labels m).card≤(cells m).card+(inputLabels (input (req m i))).card))

lemma cover_sub {A : Type*} [DecidableEq A] (m : Fin 6→A) (S : Finset (Fin 4)) :
    cover m S ⊆ labels m := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  fin_cases i <;> simp [req,reqLabels,Function.comp_def] at hx <;>
    rcases hx with rfl|rfl|rfl <;> exact mem_image.mpr ⟨_,mem_univ _,rfl⟩

lemma input_sub {A : Type*} [DecidableEq A] (m : Fin 6→A) (i : Fin 4) :
    inputLabels (input (req m i)) ⊆ labels m := by
  intro x hx
  fin_cases i <;> simp [req,inputLabels,input] at hx <;>
    rcases hx with rfl|rfl <;> exact mem_image.mpr ⟨_,mem_univ _,rfl⟩

end StrausWilf
