# Lean verification: exact Rényi radii for locally perfect graphs

The main theorem is `LocalRenyi.locally_perfect_renyi` in [WeightedPerfect.lean](WeightedPerfect.lean). For a finite simple graph with perfect open neighborhoods, it proves the interval of Rényi radius identities and the three operational equalities in [the note](../solution.md). The radius is on the multiplicative scale, and the operational rates are in bits.

The local coloring budget, frame estimate, passage to finite complex matrices, optimization at order one half, and extension to the entire interval are proved in Lean. [Neighborhoods.lean](Neighborhoods.lean) applies the criterion to triangle-free graphs and line graphs. [OddCycle.lean](OddCycle.lean) computes the fractional packing optimum for the cycle on `ZMod n` when `n ≥ 5`; in particular, its value on an odd cycle is `n/2`.

## External mathematical inputs

- Rational linear-programming attainment for fractional packing supplies nonnegative integer numerators, a common positive denominator and an attained optimum $A=\alpha^*(G)$. The packing constraints and the objective value are explicit parameters in the main theorem.
- [Lovász's replication theorem](https://doi.org/10.1016/0012-365X(72)90006-4) supplies multicoloring for an induced perfect graph with integer demands and a weighted clique bound. Lean proves that restricting the packing to the neighborhood of $i$ gives the budget $1-a_i$. For the line-graph consequence the weak perfect graph theorem supplies perfection of a graph covered by two cliques, whose complement is bipartite.
- [Mghirbi and Douglas, Eq. (11) and Proposition 3.3](https://arxiv.org/html/2610.20775v1#S3), supply the projection formula, the positivity and monotonicity of the radius, its general upper bound, and the order-one and order-two identifications. The order-one-half formula is expressed using the positive Hilbert–Schmidt-unit square root of a faithful trace-one center, with the compressed Hilbert–Schmidt norm squared.
- [Duan and Winter, Section V](https://arxiv.org/abs/1409.3426), supply the order of the operational quantities. Lean uses that chain to identify the middle term.

The external results are named theorem parameters. The endpoint axiom reports contain only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Replay

Use Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. From that Mathlib checkout, run `lake env python3 /absolute/path/to/lean/verify.py`. The verifier compiles all nine modules into a fresh directory and checks the axiom inventory of the main theorem and its graph consequences.
