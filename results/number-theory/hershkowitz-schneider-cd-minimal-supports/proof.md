# Proof summary

For each target k, collect the positive differences of S divisible by k. Their gcd equals k precisely when for every prime q at least one pair congruent modulo k separates modulo kq. This is equivalent to strict refinement of the corresponding congruence partitions. A point is essential precisely when deleting it destroys one of these refinements, equivalently there was just one split block and its two subblocks include that singleton. Gcds have finite certificates, so inclusion-minimal sets are finite.

For arbitrary cardinality m>=4n, assign one distinct prime p_i>n to each element, nonzero at its own prime and zero at all others. For each k embed one pair at exact difference kP/(p_i p_j), where P is the prime product. Add individual partners matching the special elements modulo lcm(1,...,n), with the same unique-prime residue rule. Every element then has a partner modulo every target k, so no p_i divides the gcd of k-multiple differences. The special pair forces that gcd to be exactly k. Deleting any one element makes every remaining difference divisible by its own prime, destroying sufficiency.

See note.tex for the complete proof.
