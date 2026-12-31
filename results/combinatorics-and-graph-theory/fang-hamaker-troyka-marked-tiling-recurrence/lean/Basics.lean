import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.InsertIdx
import Mathlib.Tactic.Ring

namespace FHT
open Finset
noncomputable section

/-- Boolean words, read from the rightmost tile to the leftmost tile.
False is a monomer, true a domino. -/
def dom (w : List Bool) : ℕ := w.count true
def mon (w : List Bool) : ℕ := w.count false
def weight (w : List Bool) : ℕ := w.length + dom w

@[simp] theorem dom_nil : dom [] = 0 := rfl
@[simp] theorem mon_nil : mon [] = 0 := rfl
@[simp] theorem weight_nil : weight [] = 0 := rfl
@[simp] theorem dom_false (w : List Bool) : dom (false :: w) = dom w := by simp [dom]
@[simp] theorem dom_true (w : List Bool) : dom (true :: w) = dom w + 1 := by simp [dom]
@[simp] theorem mon_false (w : List Bool) : mon (false :: w) = mon w + 1 := by simp [mon]
@[simp] theorem mon_true (w : List Bool) : mon (true :: w) = mon w := by simp [mon]

theorem length_eq (w : List Bool) : w.length = dom w + mon w := by
  induction w with
  | nil => simp
  | cons a w ih => cases a <;> simp <;> omega

theorem weight_eq (w : List Bool) : weight w = 2 * dom w + mon w := by
  unfold weight
  rw [length_eq]
  omega

@[simp] theorem weight_false (w : List Bool) : weight (false :: w) = weight w + 1 := by
  simp [weight, Nat.add_right_comm]
@[simp] theorem weight_true (w : List Bool) : weight (true :: w) = weight w + 2 := by
  simp [weight]; omega

abbrev Shape (n : ℕ) := {w : List Bool // weight w = n}

theorem shape_length_le {n : ℕ} (w : Shape n) : w.1.length ≤ n := by
  have := w.2
  unfold weight at this
  omega

/-- Finite encoding by the length and entries of the word. -/
def shapeCode {n : ℕ} (w : Shape n) :
    Σ m : Fin (n+1), (Fin m.val → Bool) :=
  ⟨⟨w.1.length, by have := shape_length_le w; omega⟩, w.1.get⟩

theorem shapeCode_injective (n : ℕ) : Function.Injective (@shapeCode n) := by
  intro u v h
  have he : u.1 = v.1 := by
    have H := congrArg (fun z : Σ m : Fin (n+1), (Fin m.val → Bool) => List.ofFn z.2) h
    simpa [shapeCode] using H
  exact Subtype.ext he

instance (n : ℕ) : Finite (Shape n) := Finite.of_injective _ (shapeCode_injective n)
noncomputable instance (n : ℕ) : Fintype (Shape n) := Fintype.ofFinite _

/-- Positions of tiles of a specified type, including their actual indices. -/
abbrev Pos (w : List Bool) (b : Bool) := {i : Fin w.length // w.get i = b}


theorem pos_card (w : List Bool) (b : Bool) : Fintype.card (Pos w b) = w.count b := by
  classical
  rw [Fintype.card_subtype]
  exact Fin.card_filter_univ_eq_vector_get_eq_count b (⟨w, rfl⟩ : List.Vector Bool w.length)

/-- The order-respecting enumeration of the tile positions of one type. -/
def posRank (w : List Bool) (b : Bool) : Fin (w.count b) ≃ Pos w b := by
  classical
  let S : Finset (Fin w.length) := univ.filter (fun i => w.get i = b)
  have hc : S.card = w.count b := by
    rw [← pos_card w b, Fintype.card_subtype]
  exact (S.orderIsoOfFin hc).toEquiv.trans
    (Equiv.subtypeEquivRight (fun i => by simp [S, Pos]))

/-- Every label appears on exactly one domino, as a permutation on their
right-to-left ranks. -/
abbrev Labels (w : List Bool) := Equiv.Perm (Fin (dom w))

abbrev Tiling (n : ℕ) := Σ w : Shape n, Labels w.1


def a (n : ℕ) : ℕ := Fintype.card (Tiling n)
def EndsDomino {n : ℕ} (t : Tiling n) : Prop := t.1.1.head? = some true
abbrev FinalDomino (n : ℕ) := {t : Tiling n // EndsDomino t}
noncomputable instance (n : ℕ) : Fintype (FinalDomino n) := by
  classical
  exact Fintype.ofFinite _
def b (n : ℕ) : ℕ := Fintype.card (FinalDomino n)

abbrev Marked (n : ℕ) := Σ t : Tiling n, Pos t.1.1 false

def R (n : ℕ) : ℕ := Fintype.card (Marked n)

abbrev Gap (n : ℕ) := Σ t : Tiling n, Fin (t.1.1.length + 1)


abbrev AppendChoice (n : ℕ) := Σ t : Tiling n, Fin (dom t.1.1 + 1)


end
end FHT
