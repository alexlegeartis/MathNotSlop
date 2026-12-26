# Proof summary

The source's A6 asks that every order-bounded non-order-convergent sequence admit two order-convergent subsequences with distinct limits. All other axioms hold for ordinary order convergence.

Regularity forces Dedekind σ-completeness by considering increasing bounded sequences. For components of a positive element u, any nonzero residual component disjoint from all exact binary branches of a sequence yields a counterexample to A6: enumerate every finite cylinder partition of the residual in successive blocks. The sequence has unequal lower and upper order limits, but any convergent subsequence must limit to zero because a nonzero tail meet would lie in an exact infinite branch. Thus exact branches form an order-dense partition. Also their realized binary patterns cannot form a splitting family, since each component sequence has a convergent subsequence.

Conversely, an infinite index set not split by any realized pattern gives an order-convergent subsequence of each component sequence. For x_n in [0,u], form the support projections of (x_n−ru)^+ at all rational r. Diagonal extraction makes these component sequences converge, and their mesh sums approximate x_n with error at most u/m. This gives order sequential compactness. To obtain two distinct limits, use the order-dense exact branches of the entire countable threshold family: on each branch c, x_n restricts to a scalar multiple t_n(c)c. Nonconvergence forces some such scalar sequence to oscillate, since projections preserve the lower and upper order limits. Extract separate low and high subsequences, and refine each by order sequential compactness. Their limiting projections, hence limits, are distinct.

For complete lattices a splitting family can be encoded by arbitrary joins of disjoint components, proving the sharp splitting-number chain condition. Its converse follows because the disjoint nonzero exact branch family has size smaller than the splitting number. In the merely σ-complete case the pattern test is essential, as the countable-exception function-space example shows.

See note.tex for the full source wording and proof.
