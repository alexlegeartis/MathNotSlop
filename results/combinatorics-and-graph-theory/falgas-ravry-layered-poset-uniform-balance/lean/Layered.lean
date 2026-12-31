import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

open Finset
namespace Layered

abbrev Coord {s : ℕ} (n : Fin s → ℕ) := Σ j : Fin s, Fin (n j)
abbrev NonemptySet (m : ℕ) := {v : Finset (Fin m) // v ≠ ∅}
abbrev Code {s : ℕ} (n : Fin s → ℕ) := Option (Σ j : Fin s, NonemptySet (n j))

variable {s : ℕ} (n : Fin s → ℕ)

noncomputable def labels (c : Code n) (j : Fin s) : Finset (Fin (n j)) :=
  match c with
  | none => ∅
  | some ⟨i,u⟩ =>
    if h : i = j then h ▸ u.1 else if i < j then univ else ∅

noncomputable def bit (c : Code n) (i : Coord n) : Bool :=
  if i.2 ∈ labels n c i.1 then true else false

theorem labels_none (j : Fin s) : labels n none j = ∅ := rfl
theorem labels_same (j : Fin s) (u : NonemptySet (n j)) :
    labels n (some ⟨j,u⟩) j = u.1 := by simp [labels]
theorem labels_before {i j : Fin s} (h : j < i) (u : NonemptySet (n i)) :
    labels n (some ⟨i,u⟩) j = ∅ := by
  simp [labels,ne_of_gt h,not_lt_of_ge h.le]
theorem labels_after {i j : Fin s} (h : i < j) (u : NonemptySet (n i)) :
    labels n (some ⟨i,u⟩) j = univ := by
  simp [labels,ne_of_lt h,h]

def admissible (f : ∀ j : Fin s, Finset (Fin (n j))) : Prop :=
  ∀ i j, i < j → f i ≠ ∅ → f j = univ

theorem labels_admissible (c : Code n) : admissible n (labels n c) := by
  intro i j hij hi
  cases c with
  | none => exact (hi rfl).elim
  | some p =>
    rcases p with ⟨k,u⟩
    have hk : k ≤ i := le_of_not_gt fun h => hi (labels_before n h u)
    exact labels_after n (lt_of_le_of_lt hk hij) u

theorem labels_injective : Function.Injective (labels n) := by
  intro c d h
  cases c with
  | none =>
    cases d with
    | none => rfl
    | some p =>
      rcases p with ⟨j,u⟩
      have hh := congrFun h j
      rw [labels_none,labels_same] at hh
      exact (u.2 hh.symm).elim
  | some p =>
    rcases p with ⟨i,u⟩
    cases d with
    | none =>
      have hh := congrFun h i
      rw [labels_none,labels_same] at hh
      exact (u.2 hh).elim
    | some q =>
      rcases q with ⟨j,v⟩
      rcases lt_trichotomy i j with hij | hij | hij
      · have hh := congrFun h i
        rw [labels_same,labels_before n hij v] at hh
        exact (u.2 hh).elim
      · subst j
        have hh := congrFun h i
        rw [labels_same,labels_same] at hh
        have huv : u = v := Subtype.ext hh
        subst v
        rfl
      · have hh := congrFun h j
        rw [labels_before n hij u,labels_same] at hh
        exact (v.2 hh.symm).elim

theorem labels_surjective_admissible (f : ∀ j : Fin s, Finset (Fin (n j)))
    (hf : admissible n f) : ∃ c : Code n, labels n c = f := by
  classical
  let S : Finset (Fin s) := univ.filter (fun j => f j ≠ ∅)
  by_cases h : S.Nonempty
  · let i := S.min' h
    have hi : f i ≠ ∅ := (mem_filter.mp (S.min'_mem h)).2
    refine ⟨some ⟨i,⟨f i,hi⟩⟩,?_⟩
    funext j
    rcases lt_trichotomy j i with hj | hj | hj
    · rw [labels_before n hj]
      symm
      by_contra hn
      have hm : j ∈ S := mem_filter.mpr ⟨mem_univ _,hn⟩
      exact (not_le_of_gt hj) (S.min'_le j hm)
    · subst j
      exact labels_same n i _
    · rw [labels_after n hj, hf i j hj hi]
  · refine ⟨none,?_⟩
    funext j
    rw [labels_none]
    symm
    by_contra hn
    exact h ⟨j,mem_filter.mpr ⟨mem_univ _,hn⟩⟩

noncomputable def labelEquiv :
    Code n ≃ {f : ∀ j : Fin s, Finset (Fin (n j)) // admissible n f} :=
  Equiv.ofBijective (fun c => ⟨labels n c,labels_admissible n c⟩)
    ⟨fun _ _ h => labels_injective n (congrArg Subtype.val h),
     fun f => by obtain ⟨c,hc⟩ := labels_surjective_admissible n f.1 f.2
                 exact ⟨c,Subtype.ext hc⟩⟩

theorem card_nonemptySet (m : ℕ) : Fintype.card (NonemptySet m) = 2^m - 1 := by
  classical
  rw [Fintype.card_subtype_compl]
  simp [Fintype.card_finset]

def total : ℕ := ∑ j : Fin s, n j
def count : ℕ := 1 + ∑ j : Fin s, (2^(n j)-1)

theorem card_coord : Fintype.card (Coord n) = total n := by
  simp [Coord,total,Fintype.card_sigma]

theorem card_code : Fintype.card (Code n) = count n := by
  simp [Code,count,Fintype.card_option,Fintype.card_sigma,card_nonemptySet,Nat.add_comm]

end Layered

