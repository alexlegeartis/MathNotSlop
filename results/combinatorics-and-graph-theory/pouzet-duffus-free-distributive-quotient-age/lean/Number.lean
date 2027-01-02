import Core
namespace FDColor
open Finset Function
lemma number {n : ℕ} (R : Fin n → Fin n → Prop) (irrefl : ∀ i, ¬R i i)
    (trich : ∀ i j, i ≠ j → R i j ∨ R j i) (asym : ∀ i j, R i j → ¬R j i)
    (trans : ∀ i j k, R i j → R j k → R i k) :
    ∃ num : Fin n → ℕ, Injective num ∧ (∀ i, 0 < num i ∧ num i ≤ n) ∧
      (∀ i j, R i j → num j < num i) := by
  classical
  let S := fun i => univ.filter (R i)
  let num := fun i => (S i).card + 1
  have ord (i j : Fin n) (h : R i j) : num j < num i := by
    apply Nat.succ_lt_succ
    apply Finset.card_lt_card
    constructor
    · intro k hk
      exact mem_filter.mpr ⟨mem_univ _,trans i j k h (mem_filter.mp hk).2⟩
    · intro sub
      exact irrefl j (mem_filter.mp (sub (show j ∈ S i from mem_filter.mpr ⟨mem_univ _,h⟩))).2
  refine ⟨num,?_,?_,ord⟩
  · intro i j he
    by_contra hn
    rcases trich i j hn with h|h
    · exact (ord i j h).ne he.symm
    · exact (ord j i h).ne he
  · intro i
    refine ⟨Nat.succ_pos _,?_⟩
    have hs : S i ⊂ univ := by
      refine ⟨subset_univ _,fun h => ?_⟩
      exact irrefl i (mem_filter.mp (h (mem_univ i))).2
    have hc := Finset.card_lt_card hs
    rw [card_univ,Fintype.card_fin] at hc
    exact hc
end FDColor
