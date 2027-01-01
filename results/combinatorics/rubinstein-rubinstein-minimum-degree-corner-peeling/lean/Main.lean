import Sign
namespace CornerPeeling
open scoped BigOperators

/-- Literal negation of the general-class conditional after Example 13,
explicitly identified by Rubinstein–Rubinstein with their Question 50.
Not a claim about the restriction to maximum classes. -/
theorem question50_general :
    ¬∀ (n:ℕ) (D:Class (Fin n)), CornerPeelable D → MinCornerPeelable D := by
  intro h
  exact no_min_corner_peel (h 8 C corner_peelable)

/-- Every substantive claim of the original 17-concept counterexample. -/
theorem full_note :
    ∃ (D:Family) (L:Set Point), D.card=17 ∧ Ample D ∧ HasVCDim D 3 ∧
      D.card ≠ (∑ j∈Finset.range 4, Nat.choose 8 j) ∧
      CornerPeelable D ∧ ¬MinCornerPeelable D ∧
      IsOpen L ∧ Convex ℝ L ∧ L.Nonempty ∧ Realizes L D := by
  exact ⟨C,K,card_C,ample,vc_three,not_maximum,corner_peelable,no_min_corner_peel,
    K_open,K_convex,⟨emptyPoint,empty_in_K⟩,K_realizes⟩

#print axioms CornerPeeling.cube_face
#print axioms CornerPeeling.degree_eq_dirs
#print axioms CornerPeeling.corner_iff
#print axioms CornerPeeling.order_valid
#print axioms CornerPeeling.no_min_corner_peel
#print axioms CornerPeeling.shattered_exact
#print axioms CornerPeeling.vc_three
#print axioms CornerPeeling.K_open
#print axioms CornerPeeling.K_convex
#print axioms CornerPeeling.K_realizes
#print axioms CornerPeeling.question50_general
#print axioms CornerPeeling.full_note
end CornerPeeling
