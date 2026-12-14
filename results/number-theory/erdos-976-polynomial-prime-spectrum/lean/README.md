# Lean verification: Erdős #976

[Erdos976.lean](Erdos976.lean) verifies both conclusions of the note for the
actual product of polynomial values. The theorem
[`OSP.Erdos976.erdos_976_product_answer`](Erdos976.lean#L2946) states that:

- the largest prime divisor, divided by the degree scale (N^d), tends to
  the leading coefficient divided by the fixed divisor;
- for every positive threshold (t), the number of **distinct** prime divisors
  above (tN^d), normalized by ((log N)/N), converges to the stated
  finite cofactor sum.

The external input is [`SingleBH`](Erdos976.lean#L623), the ordinary
single-polynomial Bateman–Horn conjecture for admissible irreducible
integer polynomials with positive leading coefficient. It states convergence
of the ordered product of local factors and the corresponding normalized
prime-value count. No multi-polynomial conjecture or additional theorem
hypothesis is used. Bateman–Horn itself is **not** proved here.

Lean checks the local factors and their convergence, the threshold windows,
the productive residue classes, and the negligibility of repeated primes
between distinct cofactors. It also checks positivity of the contribution of
the fixed divisor. The final declaration uses only `propext`,
`Classical.choice`, and `Quot.sound` beyond its explicit inputs.

## Replay

Use Lean 4.33.1 with Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. From the pinned Mathlib
checkout with its artifacts built:

```sh
lake env lean -j1 /absolute/path/to/lean/Erdos976.lean
```

The file contains all intermediate proofs and only imports Mathlib modules.
