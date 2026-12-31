import Mathlib.Tactic
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Multiset

namespace Taxicab
open Multiset

def weight (k i : ℕ) : ℕ := i^k - 1
def powerSum (k : ℕ) (s : Multiset ℕ) : ℕ := (s.map (fun i => i^k)).sum
def excess (k : ℕ) (s : Multiset ℕ) : ℕ := (s.map (weight k)).sum

-- Unordered representations of L by exactly j positive kth powers.
def reprs (k j L : ℕ) : Set (Multiset ℕ) :=
  {s | (∀ i ∈ s, 1 ≤ i) ∧ s.card = j ∧ powerSum k s = L}

-- The multiset stores bases, each ≥ 2, of the weights i^k−1.
def parts (k E : ℕ) : Set (Multiset ℕ) :=
  {s | (∀ i ∈ s, 2 ≤ i) ∧ excess k s = E}

def limited (k j E : ℕ) : Set (Multiset ℕ) :=
  {s | s ∈ parts k E ∧ s.card ≤ j}

noncomputable def P (k E : ℕ) : ℕ := (parts k E).ncard
noncomputable def Pj (k j E : ℕ) : ℕ := (limited k j E).ncard

def dropOnes (s : Multiset ℕ) : Multiset ℕ := s.filter (fun i => 2 ≤ i)
def restore (j : ℕ) (s : Multiset ℕ) : Multiset ℕ :=
  s + replicate (j - s.card) 1

@[simp] theorem powerSum_add (k : ℕ) (s t : Multiset ℕ) :
    powerSum k (s+t) = powerSum k s + powerSum k t := by simp [powerSum]
@[simp] theorem excess_add (k : ℕ) (s t : Multiset ℕ) :
    excess k (s+t) = excess k s + excess k t := by simp [excess]
@[simp] theorem powerSum_replicate (k a n : ℕ) :
    powerSum k (replicate n a) = n * a^k := by simp [powerSum]
@[simp] theorem excess_replicate (k a n : ℕ) :
    excess k (replicate n a) = n * weight k a := by simp [excess]

theorem powerSum_eq_card_add (k : ℕ) (s : Multiset ℕ)
    (hs : ∀ i ∈ s, 1 ≤ i) : powerSum k s = s.card + excess k s := by
  induction s using Multiset.induction_on with
  | empty => simp [powerSum, excess]
  | cons a t ih =>
    have ha := hs a (mem_cons_self a t)
    have ht : ∀ i ∈ t, 1 ≤ i := fun i hi => hs i (mem_cons_of_mem hi)
    have hpow : 1 ≤ a^k := Nat.one_le_pow k a (by omega)
    simp only [powerSum, excess, map_cons, sum_cons, card_cons] at *
    rw [ih ht]
    unfold weight
    omega

theorem drop_mem (s : Multiset ℕ) : ∀ i ∈ dropOnes s, 2 ≤ i := by
  intro i hi
  exact (mem_filter.mp hi).2

theorem repeat_one (u : Multiset ℕ) (hu : ∀ i ∈ u, i = 1) :
    u = replicate u.card 1 := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons a v ih =>
    have ha := hu a (mem_cons_self a v)
    have hv : ∀ i ∈ v, i=1 := fun i hi => hu i (mem_cons_of_mem hi)
    rw [card_cons, replicate_succ, ih hv, ha]
    simp

theorem decompose (s : Multiset ℕ) (hs : ∀ i ∈ s, 1 ≤ i) :
    s = restore s.card (dropOnes s) := by
  let t := dropOnes s
  let u := s.filter (fun i => ¬2 ≤ i)
  have he : t + u = s := filter_add_not _ _
  have hu : ∀ i ∈ u, i = 1 := by
    intro i hi
    have hh := mem_filter.mp hi
    have h1 := hs i hh.1
    omega
  have hrepl : u = replicate u.card 1 := repeat_one u hu
  have hc : t.card + u.card = s.card := by rw [← card_add, he]
  change s = t + replicate (s.card - t.card) 1
  rw [show s.card - t.card = u.card by omega, ← hrepl, he]

theorem restore_drop (j : ℕ) (s : Multiset ℕ)
    (hs : ∀ i ∈ s, 2 ≤ i) : dropOnes (restore j s) = s := by
  unfold dropOnes restore
  rw [filter_add, filter_eq_self.mpr hs]
  have h : (replicate (j - s.card) (1:ℕ)).filter (fun i => 2 ≤ i) = 0 := by
    apply filter_eq_nil.mpr
    intro i hi
    have := eq_of_mem_replicate hi
    omega
  rw [h, add_zero]

theorem restore_mem (k j E : ℕ) {s : Multiset ℕ}
    (hs : s ∈ limited k j E) : restore j s ∈ reprs k j (j+E) := by
  rcases hs with ⟨⟨hs, hsum⟩, hc⟩
  have hpos : ∀ i ∈ s, 1 ≤ i := fun i hi => by have := hs i hi; omega
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rcases mem_add.mp hi with hi | hi
    · exact hpos i hi
    · have h := eq_of_mem_replicate hi
      omega
  · simp [restore, card_add, card_replicate, Nat.add_sub_of_le hc]
  · simp [restore, powerSum_eq_card_add k s hpos, hsum]
    omega

theorem drop_mem_limited (k j E : ℕ) {s : Multiset ℕ}
    (hs : s ∈ reprs k j (j+E)) : dropOnes s ∈ limited k j E := by
  rcases hs with ⟨hs, hc, hp⟩
  have hle : (dropOnes s).card ≤ j := by
    rw [← hc]
    exact card_le_card (filter_le _ _)
  have hdecomp : s = restore s.card (dropOnes s) := decompose s hs
  have hsum : powerSum k s = powerSum k (dropOnes s) + (s.card - (dropOnes s).card) := by
    conv_lhs => rw [hdecomp]
    simp [restore]
  have hdpos : ∀ i ∈ dropOnes s, 1 ≤ i := fun i hi => by have := drop_mem s i hi; omega
  rw [powerSum_eq_card_add k _ hdpos, hc, hp] at hsum
  exact ⟨⟨drop_mem s, by omega⟩, hle⟩

theorem repr_image (k j E : ℕ) :
    reprs k j (j+E) = restore j '' limited k j E := by
  ext s
  constructor
  · intro hs
    have hp := hs.1
    refine ⟨dropOnes s, drop_mem_limited k j E hs, ?_⟩
    rw [← hs.2.1, ← decompose s hp]
  · rintro ⟨t, ht, rfl⟩
    exact restore_mem k j E ht

theorem repr_count (k j E : ℕ) :
    (reprs k j (j+E)).ncard = Pj k j E := by
  unfold Pj
  rw [repr_image]
  apply Set.InjOn.ncard_image
  intro s hs t ht he
  have h := congrArg dropOnes he
  rwa [restore_drop j s hs.1.1, restore_drop j t ht.1.1] at h

theorem repr_lower (k j L : ℕ) {s : Multiset ℕ} (hs : s ∈ reprs k j L) : j ≤ L := by
  rw [← hs.2.1, ← hs.2.2, powerSum_eq_card_add k s hs.1]
  omega

end Taxicab
