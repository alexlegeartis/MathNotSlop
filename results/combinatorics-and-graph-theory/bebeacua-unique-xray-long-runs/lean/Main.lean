/-
Full rank14 Lean proof of the pinned Bebeacua–Mansour–Postnikov–Severini
counterexample. See CROSSWALK.md for exact manuscript/source correspondence.
All declarations are mathematical proofs from mathlib and core Lean.
-/
import Padding

namespace Bebeacua

/-- The printed transpositions have no fixed indices; the explicit
permutation's sole fixed point is 3k+1. -/
theorem family_only_fixed (k : ℕ) (r : Row (order k)) :
    family k r=r ↔ r.val=fixedPoint k := by
  constructor
  · intro h
    have hv := congrArg (fun x : Row (order k) => x.val) h
    change familyVal k r.val=r.val at hv
    rcases row_partition (row_bounds r).1 (row_bounds r).2 with
      ⟨j,hj,he⟩|⟨j,hj,he⟩|⟨j,hj,he⟩|⟨j,hj,he⟩|he
    · rw [he,value_a k j hj] at hv
      exact False.elim (high_pair_distinct k j hj hv.symm)
    · rw [he,value_b k j hj] at hv
      exact False.elim (low_pair_distinct k j hj hv.symm)
    · rw [he,value_lo k j hj] at hv
      exact False.elim (low_pair_distinct k j hj hv)
    · rw [he,value_hi k j hj] at hv
      exact False.elim (high_pair_distinct k j hj hv)
    · exact he
  · intro h
    apply Subtype.ext
    simp [family_apply_val,h]

/-- The high band is a maximal run (zero neighbors), for exactly the
k≥1 range in the note. Indices in Lean are zero based. -/
theorem family_high_run_exact (k : ℕ) (hk : 1≤k) :
    PositiveRun (family k) (5*k) (k+1) ∧
    hist (family k) (5*k+1)=0 ∧ hist (family k) (6*k+3)=0 := by
  refine ⟨family_positive_run k,?_,?_⟩
  · rw [family_hist]
    unfold targetHist LowBand HighBand finalSum
    split_ifs <;> omega
  · rw [family_hist]
    unfold targetHist LowBand HighBand finalSum
    split_ifs <;> omega

#print axioms antidiagonal_card_hist
#print axioms xray_eq_iff_hist
#print axioms familyVal_invol
#print axioms family_hist
#print axioms family_only_fixed
#print axioms lowRows_card
#print axioms lowRows_eq
#print axioms two_cells_exhaust
#print axioms force_high_pair
#print axioms force_low_pair
#print axioms stage_succ
#print axioms hasTarget_unique
#print axioms all_k_unique_target
#print axioms degeneracy_one_iff
#print axioms family_uniqueXray
#print axioms all_k_family
#print axioms family_high_run_exact
#print axioms example_permutation
#print axioms example_xray
#print axioms example_unique
#print axioms original_conjecture_false
#print axioms pad_hist
#print axioms highest_pos_forces_top
#print axioms pad_preserves_unique
#print axioms pad_preserves_run
#print axioms all_orders_run_lower_bound
end Bebeacua
