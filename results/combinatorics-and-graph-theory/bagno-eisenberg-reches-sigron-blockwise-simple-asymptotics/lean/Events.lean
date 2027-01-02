import Basics
import Prescribed
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
namespace Blockwise
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Starts (n : ℕ) (l : ι→ℕ) := (i:ι) → Fin (n-l i+1)
def fixedEvent (n : ℕ) (l : ι→ℕ) (A B : Starts n l) : Finset (Perm n) := by
  classical
  exact univ.filter (fun p => (Set.univ : Set ι).PairwiseDisjoint (fun i=>seg n (A i).val (l i)) ∧
    ∀ i, At p (A i).val (B i).val (l i))
def events (n : ℕ) (l : ι→ℕ) : Finset (Perm n) := by
  classical
  exact (univ : Finset (Starts n l × Starts n l)).biUnion fun z=>fixedEvent n l z.1 z.2
lemma fixedEvent_card (n : ℕ) (l : ι→ℕ) (hl : ∀ i,l i≤n) (A B : Starts n l) :
    (fixedEvent n l A B).card ≤ (∏ i,(l i).factorial)*(n-∑ i,l i).factorial := by
  classical
  by_cases h : (Set.univ : Set ι).PairwiseDisjoint (fun i=>seg n (A i).val (l i))
  · have H := prescribed (fun i=>seg n (A i).val (l i)) (fun i=>seg n (B i).val (l i)) h
        (fixedEvent n l A B) (by intro p hp i; exact (((mem_filter.mp hp).2.2 i).2.2))
    have R (i : ι) : (seg n (A i).val (l i)).card=l i := seg_card (by
      have := (A i).isLt; have := hl i; omega)
    simp_rw [R] at H
    exact H
  · have e : fixedEvent n l A B=∅ := by ext p; simp [fixedEvent,h]
    simp [e]
lemma events_card (n : ℕ) (l : ι→ℕ) (hl : ∀ i,l i≤n) :
    (events n l).card ≤ (∏ i,(n-l i+1))^2*((∏ i,(l i).factorial)*(n-∑ i,l i).factorial) := by
  classical
  unfold events
  refine (Finset.card_biUnion_le_card_mul _ _ _ (fun z _=>fixedEvent_card n l hl z.1 z.2)).trans_eq ?_
  rw [card_univ,Fintype.card_prod,Fintype.card_pi]
  simp only [Fintype.card_fin,pow_two]
lemma mem_events_intro {n : ℕ} (p : Perm n) (l : ι→ℕ) (A B : ι→ℕ)
    (hd : (Set.univ : Set ι).PairwiseDisjoint (fun i=>seg n (A i) (l i)))
    (h : ∀ i,At p (A i) (B i) (l i)) : p∈events n l := by
  classical
  let a : Starts n l := fun i=>⟨A i,by have := (h i).1; omega⟩
  let b : Starts n l := fun i=>⟨B i,by have := (h i).2.1; omega⟩
  apply mem_biUnion.mpr
  refine ⟨(a,b),mem_univ _,?_⟩
  exact mem_filter.mpr ⟨mem_univ _,hd,h⟩
lemma event_single {n j : ℕ} {p : Perm n} {a b : ℕ} (h : At p a b j) :
    p∈events n (fun _ : Unit=>j) := by
  apply mem_events_intro p _ (fun _=>a) (fun _=>b)
  · intro i _ z _ ne
    exact False.elim (ne (Subsingleton.elim _ _))
  · exact fun _=>h
lemma single_card (n j : ℕ) (hj : j≤n) :
    (events n (fun _ : Unit=>j)).card≤(n-j+1)^2*(j.factorial*(n-j).factorial) := by
  simpa using events_card n (fun _ : Unit=>j) (fun _=>hj)
def pairLen (l m : ℕ) (i : Bool) : ℕ := if i then m else l
lemma event_pair {n : ℕ} (p : Perm n) (l m a b c d : ℕ)
    (h1 : At p a b l) (h2 : At p c d m)
    (hd : Disjoint (seg n a l) (seg n c m)) : p∈events n (pairLen l m) := by
  apply mem_events_intro p _ (fun i=>if i then c else a) (fun i=>if i then d else b)
  · intro i _ j _ ne
    cases i <;> cases j
    · exact (ne rfl).elim
    · simpa [pairLen,Function.onFun] using hd
    · simpa [pairLen,Function.onFun] using hd.symm
    · exact (ne rfl).elim
  · intro i; cases i
    · exact h1
    · exact h2
lemma pair_card (n l m : ℕ) (hl : l≤n) (hm : m≤n) :
    (events n (pairLen l m)).card ≤ ((n-l+1)*(n-m+1))^2*(l.factorial*m.factorial*(n-(l+m)).factorial) := by
  have H := events_card n (pairLen l m) (by
    intro i; cases i
    · exact hl
    · exact hm)
  simpa [pairLen,Fintype.prod_bool,Fintype.sum_bool,mul_comm,add_comm,mul_left_comm,mul_assoc] using H
lemma event_triple {n : ℕ} (p : Perm n) (A B : Fin 3→ℕ)
    (hd : (Set.univ : Set (Fin 3)).PairwiseDisjoint (fun i=>seg n (A i) 4))
    (h : ∀ i,At p (A i) (B i) 4) :
    p∈events n (fun _ : Fin 3=>4) :=
  mem_events_intro p _ A B hd h
lemma triple_card (n : ℕ) (hn : 4≤n) :
    (events n (fun _ : Fin 3=>4)).card ≤ ((n-4+1)^3)^2*((4:ℕ).factorial^3*(n-12).factorial) := by
  simpa [Finset.prod_const,Finset.sum_const] using events_card n (fun _ : Fin 3=>4) (fun _=>hn)
def middleSet (n : ℕ) : Finset (Perm n) := by
  classical
  exact (Finset.Icc 7 (n-5)).biUnion (fun j=>events n (fun _ : Unit=>j))
def pairTypes : Finset (ℕ×ℕ) :=
  (Finset.Icc 4 6 ×ˢ Finset.Icc 4 6).filter (fun z=>9≤z.1+z.2)
def pairSet (n : ℕ) : Finset (Perm n) := by
  classical
  exact pairTypes.biUnion (fun z=>events n (pairLen z.1 z.2))
def tripleSet (n : ℕ) : Finset (Perm n) := events n (fun _ : Fin 3=>4)
def errorSet (n : ℕ) : Finset (Perm n) := middleSet n ∪ pairSet n ∪ tripleSet n
lemma error_card (n : ℕ) :
    (errorSet n).card≤(middleSet n).card+(pairSet n).card+(tripleSet n).card := by
  unfold errorSet
  exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
end
end Blockwise
