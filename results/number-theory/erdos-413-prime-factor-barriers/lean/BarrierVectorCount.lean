import BarrierTemplateCount
open scoped BigOperators
namespace OSP.Erdos413

theorem occupied_exactCounts {P J : Type*} [Fintype P] [Fintype J] [DecidableEq J]
    (t : P → Option J) (counts : J → ℕ) (h : exactCounts t counts) :
    (occupied t).card = ∑ j : J, counts j := by
  classical
  have he (p : P) : (∑ j : J, if t p = some j then (1:ℕ) else 0) =
      if (t p).isSome then 1 else 0 := by
    cases hp : t p with
    | none => simp [hp]
    | some j => simp [hp, eq_comm]
  calc
    _ = ∑ p : P, if (t p).isSome then (1:ℕ) else 0 := by simp [occupied, Finset.sum_boole]
    _ = ∑ p : P, ∑ j : J, if t p = some j then (1:ℕ) else 0 := (Finset.sum_congr rfl fun p _ => he p).symm
    _ = ∑ j : J, ∑ p : P, if t p = some j then (1:ℕ) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      simpa only [Finset.sum_boole, Nat.cast_id] using h j

open scoped Classical in
theorem exact_vector_template_count {P J : Type*} [Fintype P] [Fintype J] [DecidableEq J]
    (counts : J → ℕ) :
    (templates (P := P) counts).card ≤ (Fintype.card P * Fintype.card J)^(∑ j : J, counts j) := by
  classical
  refine (Finset.card_le_card ?_).trans (occupied_template_count (P:=P) (J:=J) _)
  intro t ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, occupied_exactCounts t counts (Finset.mem_filter.mp ht).2⟩

#print axioms exact_vector_template_count
end OSP.Erdos413
