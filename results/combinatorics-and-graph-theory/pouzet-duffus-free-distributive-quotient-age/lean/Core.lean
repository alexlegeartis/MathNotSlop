import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
open Finset
namespace Pouzet

abbrev B (n : ℕ) := Finset (Fin n)
def FD (n : ℕ) := {I : Finset (B n) // ∀ X ∈ I, ∀ Y ⊆ X, Y ∈ I}

instance (n : ℕ) : PartialOrder (FD n) := inferInstanceAs (PartialOrder {I : Finset (B n) // ∀ X ∈ I, ∀ Y ⊆ X, Y ∈ I})
instance (n : ℕ) : DecidableEq (FD n) := inferInstanceAs (DecidableEq {I : Finset (B n) // ∀ X ∈ I, ∀ Y ⊆ X, Y ∈ I})
def empty (n : ℕ) : FD n := ⟨∅, by simp⟩
def full (n : ℕ) : FD n := ⟨univ, by simp⟩

abbrev rank {n : ℕ} (I : FD n) := I.val.card

theorem le_def {n} (I J : FD n) : I ≤ J ↔ I.val ⊆ J.val := Iff.rfl

theorem rank_lt {n} {I J : FD n} (h : I < J) : rank I < rank J := card_lt_card h
theorem rank_le {n} {I J : FD n} (h : I ≤ J) : rank I ≤ rank J := card_le_card h

theorem full_rank (n : ℕ) : rank (full n) = 2^n := by
  change (univ : Finset (B n)).card = 2^n
  simp [Fintype.card_finset]

theorem rank_bound {n} (I : FD n) : rank I ≤ 2^n := by
  rw [← full_rank]; exact rank_le (subset_univ _)

theorem erase_max {n} (I : FD n) (h : rank I ≠ 0) : ∃ J : FD n, J < I ∧ rank J + 1 = rank I := by
  classical
  have hn : I.val.Nonempty := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨X,hX,hmax⟩ := Finset.exists_max_image I.val (fun x => x.card) hn
  have hc : ∀ Y ∈ I.val.erase X, ∀ Z ⊆ Y, Z ∈ I.val.erase X := by
    intro Y hy Z hz
    rw [mem_erase] at hy ⊢
    refine ⟨?_, I.property Y hy.2 Z hz⟩
    rintro rfl
    exact hy.1 (eq_of_subset_of_card_le hz (hmax Y hy.2)).symm
  let J : FD n := ⟨I.val.erase X,hc⟩
  refine ⟨J, ?_, ?_⟩
  · exact erase_ssubset hX
  · exact card_erase_add_one hX

noncomputable def count {E : Type*} {n} (f : Finset E → FD n) (S : Finset E) (I : FD n) : ℕ := by
  classical exact (S.powerset.filter fun T => f T = I).card

structure AgeMap {E : Type*} {n} (f : Finset E → FD n) : Prop where
  onto : Function.Surjective f
  size : ∀ S T, f S = f T → S.card = T.card
  counts : ∀ S T I, f S = f T → count f S I = count f T I
  order : ∀ S T, f S ≤ f T ↔ ∃ U V, f U = f S ∧ f V = f T ∧ U ⊆ V

variable {E : Type*} {n : ℕ} {f : Finset E → FD n} (h : AgeMap f)
include h

omit h in
theorem count_pos (S : Finset E) (I : FD n) : 0 < count f S I ↔ ∃ T ⊆ S, f T = I := by
  classical
  unfold count
  rw [card_pos]
  constructor
  · rintro ⟨T,ht⟩
    exact ⟨T,mem_powerset.mp (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
  · rintro ⟨T,ht,e⟩
    exact ⟨T,mem_filter.mpr ⟨mem_powerset.mpr ht,e⟩⟩

theorem mono : Monotone f := by
  intro S T hs
  exact (h.order S T).mpr ⟨S,T,rfl,rfl,hs⟩

theorem strictly {S T : Finset E} (hs : S ⊂ T) : f S < f T := by
  refine lt_of_le_of_ne (mono h hs.le) ?_
  intro e; exact (card_lt_card hs).ne (h.size S T e)

theorem below (I : FD n) (S : Finset E) : I ≤ f S ↔ ∃ T ⊆ S, f T = I := by
  constructor
  · intro l
    obtain ⟨R,rfl⟩ := h.onto I
    obtain ⟨U,V,hu,hv,hs⟩ := (h.order R S).mp l
    have H := (count_pos (f:=f) V (f R)).mpr ⟨U,hs,hu⟩
    rw [h.counts V S (f R) hv] at H
    exact (count_pos (f:=f) S (f R)).mp H
  · rintro ⟨T,ht,rfl⟩; exact mono h ht

theorem card_le_rank (S : Finset E) : S.card ≤ rank (f S) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [card_insert_of_notMem hx]
    have H := rank_lt (strictly h (ssubset_insert hx))
    omega

theorem rank_le_card (S : Finset E) : rank (f S) ≤ S.card := by
  classical
  generalize he : rank (f S) = k
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases hk : k=0
    · omega
    obtain ⟨I,hi,hr⟩ := erase_max (f S) (by omega)
    obtain ⟨T,ht,heq⟩ := (below h I S).mp hi.le
    have hn : rank (f T) < k := by rw [heq]; omega
    have ht' : T ⊂ S := by
      refine ssubset_of_subset_of_ne ht ?_
      rintro rfl
      exact hi.ne heq.symm
    have H := ih (rank (f T)) hn T rfl
    rw [heq] at H
    have hc := card_lt_card ht'
    omega

theorem rank_eq (S : Finset E) : rank (f S) = S.card :=
  le_antisymm (rank_le_card h S) (card_le_rank h S)

theorem ground_full : ∃ S : Finset E, S.card = 2^n ∧ ∀ x : E, x ∈ S := by
  classical
  obtain ⟨S,hs⟩ := h.onto (full n)
  have H := rank_eq h S
  rw [hs,full_rank] at H
  refine ⟨S,H.symm,fun x => ?_⟩
  by_contra hx
  have b := rank_bound (f (insert x S))
  rw [rank_eq h,card_insert_of_notMem hx] at b
  omega
end Pouzet
