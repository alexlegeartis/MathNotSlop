import Steel.Decision

/-! Steel's two finite-sample inadmissibility questions (15 March 2006).
There are four labelled leaves and four states. A Sample n has n + 2 sites. -/

namespace Steel

/-- Every fully supported randomization of MP is dominated, at length n + 2. -/
theorem maximum_parsimony (n : ℕ) : Inadmissible (parsimony (n := n)) :=
  inadmissible_of_ties mp_ties

/-- Every fully supported randomization of profile ML is dominated, at length n + 4. -/
theorem maximum_likelihood (n : ℕ) : Inadmissible (profile (n := n + 2)) :=
  inadmissible_of_ties (ml_ties (Nat.le_add_left 2 n))

/-- In particular, a full-support rule dominates each uniform randomization. -/
theorem uniform_ties (n : ℕ) :
    (∃ r : Rule n, FullSupport parsimony r ∧ Dominates r (uniform parsimony)) ∧
    (∃ r : Rule (n + 2), FullSupport profile r ∧ Dominates r (uniform profile)) :=
  ⟨maximum_parsimony n _ (uniform_full _), maximum_likelihood n _ (uniform_full _)⟩

#print axioms Steel.maximum_parsimony
#print axioms Steel.maximum_likelihood
#print axioms Steel.uniform_ties
#print axioms Steel.legal_iff
#print axioms Steel.likelihood_eq
#print axioms Steel.parsimony_eq
#print axioms Steel.sum_likelihood
#print axioms Steel.profile_test
#print axioms Steel.improves

end Steel
