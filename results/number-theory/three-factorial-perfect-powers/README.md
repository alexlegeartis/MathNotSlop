# Perfect powers among sums of three distinct factorials with indices above one (1988)

Exactly three perfect powers are sums of three distinct factorials with all indices greater than one: \(32\), \(128\), and \(5184\). This is an exact classification in the stated class, not a solution of Erdős #1108.

- [Two-page proof](note.pdf) · [LaTeX source](note.tex)
- [Reproduction commands and prior work](solution.md)
- [Finite-sieve receipt](finite.log) · [Fixed-shift receipt](replay.log)

## Squares when one summand is \(1!\)

For \(2\le m\le10^8\) and arbitrary \(n>m\), the only squares \(1+m!+n!\) are \(9\) and \(841\). The replay covers the unbounded larger index through a modular exclusion, except for three fixed smaller indices handled by the published powerful-gap theorem.

- [Proof and certificate description (PDF)](square-census.pdf) · [Proof text](square-census.md)
- [Replay files and exact outputs](square-replay/)

## Fixed positive shifts of two factorials

For each fixed positive integer \(A\), essentially all the logarithmic prime-factor mass of \(A+n!+m!\) comes from primes of exponent one, uniformly in \(1\le m<n\) for sufficiently large \(n\). The threshold is computable. In particular, the three-factorial sums with smallest index \(1\) give only finitely many powerful integers. This does not give their exact list.

- [Proof (PDF)](fixed-shift-radical.pdf) · [Proof text](fixed-shift-radical.md) · [LaTeX](fixed-shift-radical.tex)

## An explicit cutoff when one summand is \(1!\)

If \(1+m!+n!\) is powerful, with \(2\le m<n\), then \(n<25\cdot2^{4{,}000{,}000}\). The proof also gives explicit lower bounds on the product of the primes of exponent one. The bound is too large for exhaustive search; it does not classify the powerful values.

- [Proof (PDF)](explicit-factorial-cutoff.pdf) · [LaTeX source](explicit-factorial-cutoff.tex)

Posted by Alexey Kravatskiy. Assisted by OpenAI Dot. Part of [SLOP](https://mathnotslop.github.io/).

[Supplementary reproducibility details](reproduction.md).

## Square-census reproduction details

In the [square replay directory](square-replay/), run `node square1m.js`, `node square10m.js`, `node square100m.js`, and `node fixed-square-shifts.js` (separately, in any order). The low and middle branches use exact integer operations in the safe JavaScript `Number` range. The upper branch uses fixed unsigned 64-bit WebAssembly residue multiplication if ordinary JavaScript products might exceed that range; operands are less than 100,015,000. The fixed-shift check obtains exact products by splitting the multiplier into its half and low bit. All four commands and full outputs are also indexed in the existing replay README.