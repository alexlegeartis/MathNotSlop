import Invol
import Mathlib.Logic.Relation

namespace FHT
open Finset
noncomputable section

/-- Order-preserving standardization is represented by keeping the surviving
positions as a subset of the original ordered set. The involution on that
subset has exactly the same order and cycle structure as its standardization. -/
structure State (n : ℕ) where
  active : Finset (Fin n)
  perm : Inv n
  closed : ∀ x ∈ active, perm.1 x ∈ active

def initial {n : ℕ} (p : Inv n) : State n := ⟨univ,p,by simp⟩

def restrictActive {n : ℕ} (s : State n) (T : Finset (Fin n))
    (h : ∀ x ∈ T, s.perm.1 x ∈ T) : State n := ⟨T,s.perm,h⟩

/-- Delete a fixed point: all surviving partners are unchanged. -/
def deleteFixed {n : ℕ} (s : State n) (i : Fin n) (h : s.perm.1 i=i) : State n :=
  ⟨s.active.erase i,s.perm, by
    intro x hx
    have hh := Finset.mem_erase.mp hx
    apply Finset.mem_erase.mpr
    refine ⟨?_,s.closed x hh.2⟩
    intro e
    exact hh.1 (s.perm.2.injective (e.trans h.symm))⟩

/-- Delete a complete two-cycle. -/
def deleteCycle {n : ℕ} (s : State n) (i : Fin n) : State n :=
  ⟨(s.active.erase i).erase (s.perm.1 i),s.perm,by
    intro x hx
    have hh := Finset.mem_erase.mp hx
    have hh' := Finset.mem_erase.mp hh.2
    apply Finset.mem_erase.mpr
    refine ⟨fun e => hh'.1 (s.perm.2.injective e),Finset.mem_erase.mpr ⟨?_,s.closed x hh'.2⟩⟩
    intro e
    exact hh.1 (s.perm.2.injective (e.trans (s.perm.2 i).symm))⟩

/-- Replace a two-cycle by two ambient fixed points; only its smaller endpoint
will remain active. Ambient inactive points serve only as index placeholders. -/
def cutCycle {n : ℕ} (p : Inv n) (i : Fin n) : Inv n := by
  let f : Fin n → Fin n := fun x => if x=i ∨ x=p.1 i then x else p.1 x
  refine ⟨f,?_⟩
  intro x
  by_cases h : x=i ∨ x=p.1 i
  · simp [f,h]
  · have H : ¬ (p.1 x=i ∨ p.1 x=p.1 i) := by
      rintro (e|e)
      · apply h
        right
        exact p.2.injective (e.trans (p.2 i).symm)
      · exact h (Or.inl (p.2.injective e))
    simp [f,h,H,p.2 x]

@[simp] theorem cutCycle_at_left {n : ℕ} (p : Inv n) (i : Fin n) :
    (cutCycle p i).1 i = i := by simp [cutCycle]

@[simp] theorem cutCycle_at_right {n : ℕ} (p : Inv n) (i : Fin n) :
    (cutCycle p i).1 (p.1 i) = p.1 i := by simp [cutCycle]

theorem cutCycle_other {n : ℕ} (p : Inv n) (i x : Fin n)
    (hx : x≠i) (hy : x≠p.1 i) :
    (cutCycle p i).1 x = p.1 x := by simp [cutCycle,hx,hy]

/-- Contract the two-cycle to its smaller endpoint, after adjacency in the
current active order has been checked by the Step rule. -/
def contractCycle {n : ℕ} (s : State n) (i : Fin n) : State n :=
  ⟨s.active.erase (s.perm.1 i),cutCycle s.perm i, by
    intro x hx
    have hh := Finset.mem_erase.mp hx
    by_cases h : x=i
    · subst x
      simpa only [cutCycle_at_left] using hx
    · rw [cutCycle_other _ _ _ h hh.1]
      exact Finset.mem_erase.mpr ⟨fun e => h (s.perm.2.injective e),s.closed x hh.2⟩⟩

/-- The alternative allowed contraction keeps the larger endpoint. -/
def contractKeepRight {n : ℕ} (s : State n) (i : Fin n) : State n :=
  ⟨s.active.erase i,cutCycle s.perm i, by
    intro x hx
    have hh := Finset.mem_erase.mp hx
    by_cases h : x=s.perm.1 i
    · subst x
      simpa only [cutCycle_at_right] using hx
    · rw [cutCycle_other _ _ _ hh.1 h]
      exact Finset.mem_erase.mpr ⟨fun e => h (s.perm.2.injective (e.trans (s.perm.2 i).symm)),s.closed x hh.2⟩⟩

/-- Definition 1.1: adjacency is adjacency among the currently surviving
vertices; standardization is thus implicit and order-preserving. -/
def Adjacent {n : ℕ} (s : State n) (i j : Fin n) : Prop :=
  i < j ∧ ∀ x ∈ s.active, ¬ (i < x ∧ x < j)

inductive Step {n : ℕ} : State n → State n → Prop
  | fixed (s : State n) (i : Fin n) (hi : i ∈ s.active) (h : s.perm.1 i = i) :
      Step s (deleteFixed s i h)
  | cycle (s : State n) (i : Fin n) (hi : i ∈ s.active) (h : s.perm.1 i ≠ i) :
      Step s (deleteCycle s i)
  | contract (s : State n) (i : Fin n) (hi : i ∈ s.active)
      (h : Adjacent s i (s.perm.1 i)) :
      Step s (contractCycle s i)
  | contractOther (s : State n) (i : Fin n) (hi : i ∈ s.active)
      (h : Adjacent s i (s.perm.1 i)) :
      Step s (contractKeepRight s i)

/-- The finite ordered matching is in the 132-avoiding structural class
when smaller 2-cycle endpoints form an initial segment of the active set. -/
def Good {n : ℕ} (s : State n) : Prop :=
  ∀ x ∈ s.active, ∀ y ∈ s.active, x<y → y<s.perm.1 y → x<s.perm.1 x

theorem good_deleteFixed {n : ℕ} (s : State n) (i : Fin n) (h : s.perm.1 i=i)
    (hg : Good s) : Good (deleteFixed s i h) := by
  intro x hx y hy hxy hys
  exact hg x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2 hxy hys

theorem good_deleteCycle {n : ℕ} (s : State n) (i : Fin n) (hg : Good s) :
    Good (deleteCycle s i) := by
  intro x hx y hy hxy hys
  exact hg x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
    y (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2 hxy hys

theorem good_contract {n : ℕ} (s : State n) (i : Fin n) (hi : i ∈ s.active)
    (ha : Adjacent s i (s.perm.1 i)) (hg : Good s) : Good (contractCycle s i) := by
  intro x hx y hy hxy hys
  have hx' := Finset.mem_erase.mp hx
  have hy' := Finset.mem_erase.mp hy
  have hyn : y ≠ i := by
    intro e
    subst y
    change i < (cutCycle s.perm i).1 i at hys
    rw [cutCycle_at_left] at hys
    exact (lt_irrefl _) hys
  change y < (cutCycle s.perm i).1 y at hys
  rw [cutCycle_other _ _ _ hyn hy'.1] at hys
  have hxn : x ≠ i := by
    intro e
    subst x
    have hjy : s.perm.1 i < y := by
      rcases lt_trichotomy y (s.perm.1 i) with hlt | heq | hgt
      · exact False.elim (ha.2 y hy'.2 ⟨hxy,hlt⟩)
      · exact False.elim (hy'.1 heq)
      · exact hgt
    have hh := hg (s.perm.1 i) (s.closed i hi) y hy'.2 hjy hys
    rw [s.perm.2] at hh
    exact (not_lt_of_ge (le_of_lt ha.1)) hh
  change x < (cutCycle s.perm i).1 x
  rw [cutCycle_other _ _ _ hxn hx'.1]
  exact hg x hx'.2 y hy'.2 hxy hys

theorem good_contractOther {n : ℕ} (s : State n) (i : Fin n)
    (ha : Adjacent s i (s.perm.1 i)) (hg : Good s) : Good (contractKeepRight s i) := by
  intro x hx y hy hxy hys
  have hx' := Finset.mem_erase.mp hx
  have hy' := Finset.mem_erase.mp hy
  have hyn : y ≠ s.perm.1 i := by
    intro e
    subst y
    change s.perm.1 i < (cutCycle s.perm i).1 (s.perm.1 i) at hys
    rw [cutCycle_at_right] at hys
    exact (lt_irrefl _) hys
  change y < (cutCycle s.perm i).1 y at hys
  rw [cutCycle_other _ _ _ hy'.1 hyn] at hys
  have hxn : x ≠ s.perm.1 i := by
    intro e
    subst x
    have hh := hg (s.perm.1 i) hx'.2 y hy'.2 hxy hys
    rw [s.perm.2] at hh
    exact (not_lt_of_ge (le_of_lt ha.1)) hh
  change x < (cutCycle s.perm i).1 x
  rw [cutCycle_other _ _ _ hx'.1 hxn]
  exact hg x hx'.2 y hy'.2 hxy hys

theorem step_good {n : ℕ} {s t : State n} (h : Step s t) (hg : Good s) : Good t := by
  cases h with
  | fixed i hi h => exact good_deleteFixed s i h hg
  | cycle i hi h => exact good_deleteCycle s i hg
  | contract i hi h => exact good_contract s i hi h hg
  | contractOther i hi h => exact good_contractOther s i h hg

theorem reach_good {n : ℕ} {s t : State n} (h : Relation.ReflTransGen Step s t)
    (hg : Good s) : Good t := by
  induction h with
  | refl => exact hg
  | tail h hs ih => exact step_good hs ih

/-- A terminal active ordered set with exactly the cycles (1) and (23).
This is literally the standardized involution 132. -/
def Pattern132 {n : ℕ} (s : State n) : Prop :=
  ∃ x y z : Fin n, x<y ∧ y<z ∧
    s.active = {x,y,z} ∧ s.perm.1 x=x ∧ s.perm.1 y=z

theorem pattern_not_good {n : ℕ} (s : State n) (h : Pattern132 s) : ¬ Good s := by
  rintro hg
  obtain ⟨x,y,z,hxy,hyz,hs,hx,hy⟩ := h
  have q := hg x (by simp [hs]) y (by simp [hs]) hxy (by simpa [hy] using hyz)
  simpa [hx] using q

/-- Reachability is reflexive (an involution contains itself) and permits
exactly the three moves used for I-containment. -/
def IContains132 {n : ℕ} (p : Inv n) : Prop :=
  ∃ s : State n, Relation.ReflTransGen Step (initial p) s ∧ Pattern132 s

def IAvoid132 {n : ℕ} (p : Inv n) : Prop := ¬ IContains132 p

theorem initial_good_avoids {n : ℕ} (p : Inv n) (hg : Good (initial p)) : IAvoid132 p := by
  rintro ⟨s,hs,hpat⟩
  exact pattern_not_good s hpat (reach_good hs hg)

end
end FHT
