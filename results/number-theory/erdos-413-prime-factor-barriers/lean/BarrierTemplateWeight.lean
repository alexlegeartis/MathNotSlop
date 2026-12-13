import BarrierVectorCRT
open scoped BigOperators
namespace OSP.Erdos413

open scoped Classical in
theorem occupied_union_vacant {P J : Type*} [Fintype P] [DecidableEq P]
    (t : P → Option J) :
    occupied t ∪ vacant t = Finset.univ := by
  classical
  ext p
  cases h : t p <;> simp [occupied,vacant,h]

theorem template_weight_factorization {P J : Type*} [Fintype P] [DecidableEq P]
    (t : P → Option J) (a b : P → ℝ) (hb : ∀ p, b p ≠ 0) :
    (∏ p ∈ occupied t, a p) * (∏ p ∈ vacant t, b p) =
      (∏ p : P, b p) * ∏ p ∈ occupied t, a p / b p := by
  classical
  rw [← occupied_union_vacant t, Finset.prod_union (present_absent t), Finset.prod_div_distrib]
  have hN : (∏ p ∈ occupied t, b p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => hb p)
  calc
    _ = (∏ p ∈ vacant t, b p) * (∏ p ∈ occupied t, a p) := mul_comm _ _
    _ = (∏ p ∈ vacant t, b p) *
        (((∏ p ∈ occupied t, a p) / (∏ p ∈ occupied t, b p)) * (∏ p ∈ occupied t, b p)) := by
      rw [div_mul_cancel₀ _ hN]
    _ = _ := by ac_rfl

#print axioms template_weight_factorization
end OSP.Erdos413
