import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Choose.Basic
namespace OSP.Erdos660
open scoped BigOperators

theorem union_lower {ι V : Type*} [DecidableEq ι] [DecidableEq V]
    (s : Finset ι) (D : ι→Finset V) (b : ℕ)
    (h : ∀ i∈s, ∀ j∈s, i≠j → ((D i) ∩ (D j)).card≤b) :
    (∑ i∈s, (D i).card) ≤ (s.biUnion D).card + b*s.card.choose 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have Hs := ih (fun x hx y hy => h x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
    have HB : ((D i) ∩ (s.biUnion D)).card≤s.card*b := by
      rw [Finset.inter_biUnion]
      refine Finset.card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ j∈s, b := Finset.sum_le_sum (fun j hj => h i (Finset.mem_insert_self i s)
          j (Finset.mem_insert_of_mem hj) (fun e => hi (e ▸ hj)))
        _ = _ := by simp
    rw [Finset.sum_insert hi, Finset.biUnion_insert, Finset.card_insert_of_notMem hi,
      Nat.choose_succ_succ, Nat.choose_one_right, Nat.mul_add]
    have Ha := Finset.card_union_add_card_inter (D i) (s.biUnion D)
    rw [Nat.mul_comm s.card b] at HB
    have htwo : s.card.choose (Nat.succ 1) = s.card.choose 2 := rfl
    rw [htwo]
    omega

theorem latitude_distance_count {ι V : Type*} [DecidableEq ι] [DecidableEq V]
    (s : Finset ι) (D : ι→Finset V) (total : Finset V) (n : ℕ)
    (hcnt : n≤s.card+2*(∑ i∈s, (D i).card))
    (hsub : ∀ i∈s, D i⊆total)
    (hov : ∀ i∈s, ∀ j∈s, i≠j→ ((D i)∩(D j)).card≤44) :
    n ≤ 2*total.card+s.card+88*s.card.choose 2 := by
  have H := union_lower s D 44 hov
  have Hs : s.biUnion D⊆total := by
    intro x h
    obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp h
    exact hsub i hi hx
  have hc := Finset.card_le_card Hs
  omega

theorem disjoint_family_lower {ι V : Type*} [DecidableEq ι] [DecidableEq V]
    (s : Finset ι) (D : ι→Finset V) (total : Finset V) (m : ℕ)
    (hcnt : ∀ i∈s, m≤(D i).card)
    (hsub : ∀ i∈s, D i⊆total)
    (hov : ∀ i∈s, ∀ j∈s, i≠j→ Disjoint (D i) (D j)) :
    s.card*m ≤ total.card := by
  have H := union_lower s D 0 (fun i hi j hj h => by
    rw [Finset.disjoint_iff_inter_eq_empty.mp (hov i hi j hj h)]
    simp)
  have hc : s.biUnion D⊆total := by
    intro x h
    obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp h
    exact hsub i hi hx
  have hs : s.card*m≤∑ i∈s, (D i).card := by
    simpa using Finset.sum_le_sum hcnt
  exact hs.trans ((by simpa using H : (∑ i∈s,(D i).card)≤(s.biUnion D).card).trans (Finset.card_le_card hc))

#print axioms latitude_distance_count
#print axioms disjoint_family_lower
end OSP.Erdos660
