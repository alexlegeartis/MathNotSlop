import ShapeWeight
import Conventional
import AtOne
namespace WQ
open Finset Polynomial
noncomputable section

/-- All feasible rectangular cases, in the polynomial ring (thus also at
singular specializations of the displayed rational products), and every
infeasible case is the zero enumerator. -/
theorem rectangular_refinement (r t s k : ℕ) :
    (¬ (k≤r ∧ k≤s ∧ r-k≤t) → Wpoly r t s k = 0) ∧
    ((k≤r ∧ k≤s ∧ r-k≤t) →
      let a := t-(r-k)
      let b := r-k
      let c := k
      Wpoly r t s k * rectDen s a b c = rectNum s a b c ∧
        rectDen s a b c ≠ 0) := by
  constructor
  · intro hn
    simp [Wpoly,infeasible hn]
  · rintro ⟨hk,hs,ht⟩
    exact ⟨rect_polynomial r t s k hk hs ht,rectDen_nonzero _ _ _ _⟩

/-- Exact termwise specialization, including all out-of-range k. -/
theorem square_refinement (s n k : ℕ) : Wpoly n n s k = squareTerm s n k :=
  square_polynomial s n k

/-- Wimberley (5.3)–(5.4) in their entirety: source's shape product equals
the actual rook enumerator equals the sum of the factored terms. -/
theorem wimberley_identity (n s : ℕ) :
    (∑ l ∈ shapes s (s+n) n, shapeProduct l) = allPoly n n s ∧
    allPoly n n s = ∑ k ∈ range (min n s+1), squareTerm s n k :=
  ⟨(all_shape_poly n n s).symm,harer_zagier n s⟩
end

#print axioms WQ.good_iff_conventional
#print axioms WQ.cost_eq
#print axioms WQ.W_rec
#print axioms WQ.F_rec
#print axioms WQ.Wlit_closed
#print axioms WQ.Wlit_zero
#print axioms WQ.gaussP_eval
#print axioms WQ.rectDen_nonzero
#print axioms WQ.rectangular_refinement
#print axioms WQ.square_refinement
#print axioms WQ.original_identity
#print axioms WQ.wimberley_identity
#print axioms WQ.ordinary_count
end WQ
