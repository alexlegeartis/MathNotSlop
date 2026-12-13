# Lean verification: balanced prime mass at asymptotic equality

[Main proof](ErdosSzemerediBalancedSieve.lean) verifies both assertions in [the note](../solution.md). For any $0<\alpha<1$, `moving_balanced_sharpness` constructs partitions for which the normalized count product tends to one and the normalized prime reciprocal masses tend to $\alpha$ and $1-\alpha$. The theorem `fixed_balanced_sharpness` constructs a single prime partition and a strictly increasing sequence on which all three limits hold.

The replay checks the finite counts, Rankin estimates, truncated inclusion–exclusion, both count asymptotics, and the fixed-partition construction. It concerns the equality-case question after equation (21), not the separate upper bound.

## Published inputs

- The [prime number theorem](https://dlmf.nist.gov/27.12) in the form `Tendsto πratio atTop (𝓝 1)`, where `πratio n = π(n) log(n) / n`. Lean derives the uniform moving-window version.
- The standard [Mertens prime sums](https://doi.org/10.1515/crll.1874.78.46) give `PrimeLogMoment` (the sum of `log p / p` is $O(\log n)$), `PrimeReciprocalBound` (the sum of `1/p` is $O$\log\log n$$), and `PrimeHarmonicMertens` (the latter sum minus $\log\log n$ converges to a constant).
- The [Mertens product theorem](https://doi.org/10.1515/crll.1874.78.46) gives `PrimeProductBound`: the product of `(1 - 1/p)⁻¹` over primes up to `n` is $O(\log n)$.

These are explicit theorem hypotheses. The endpoint axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.

## Replay

Use Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. From that Mathlib checkout, run `lake env python3 /absolute/path/to/lean/verify.py`. The verifier checks both endpoint axiom reports.
