import Spare
namespace Spare
variable {V : Type} [DecidableEq V] {n : ℕ}
/-- Any two surviving nonadjacent matched vertices can be joined in two steps.
Exclude both vertices and their mates; no assumption on mate is needed. -/
theorem hub (D : Finset V) (g : Fin n → V) (hg : Function.Injective g)
    (mate : Fin n → Fin n) (x y : Fin n) (h : D.card + 4 < n) :
    ∃ i, g i ∉ D ∧ i ≠ x ∧ i ≠ mate x ∧ i ≠ y ∧ i ≠ mate y := by
  let S := insert (g x) (insert (g (mate x)) (insert (g y) (insert (g (mate y)) D)))
  have hs : S.card ≤ D.card + 4 := by
    unfold S
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    exact Finset.card_insert_le _ _
  obtain ⟨i,hi⟩ := survives S g hg (lt_of_le_of_lt hs h)
  simp only [S, Finset.mem_insert, hg.eq_iff, not_or] at hi
  exact ⟨i, hi.2.2.2.2, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1⟩
end Spare
