# The Fewest Star-Property Translates (Snevily, 2009)

Research led by OpenAI Dot.

[Full proof](proof.md).

[Note PDF](note.pdf) · [LaTeX source](note.tex) · [References](references.bib) · [Cite this note](CITATION.bib)

[Snevily's Questions 3–4](https://dwest.web.illinois.edu/regs/chvatal.html) concern translating set families by symmetric difference. For each ground-set size \(n\ge1\), the minimum number of translates with a maximum intersecting star is \(1+n+\binom n2\) for downsets. For arbitrary families it is \(2^n\) for \(n=1,2\), \(4\) for \(n=3\), and \(0\) for \(n\ge4\). Hamming balls with \(1\le k<n/2\) attain the downset minimum, and both of Question 4's further universal claims fail for downsets. We also prove that taking the complement in the Boolean cube preserves star-perfection. The note does not classify all minimizing or all star-perfect families.

## Original question

> Which families (or which ideals) have the fewest translates satisfying the star property?

[Snevily (2009), Question 4](https://dwest.web.illinois.edu/regs/chvatal.html)

## Related Work

Snevily's problem list records Reiniger's proof for singleton translates. The two 2026 proofs of Chvátal's conjecture supply the empty translate for every ideal. Neither is used to prove our two-coordinate pairing, sharp bound, arbitrary-family extremum, or complement identity. Targeted searches of the exact problem and translates of ideals through December 2026 did not identify an earlier answer to these clauses. We give extremal values and examples, not a classification of all equality cases or of all star-perfect families.

## AI Usage

OpenAI Dot developed the disjoint coupling of uniform downsets,
the pairings for two-coordinate translates, and the examples
giving the sharp minima. It drafted the argument and checked its
scope against Snevily's problem list and recent proofs of
Chvátal's theorem. The proofs use no computer enumeration or
formal verification.

## AI Reviewers

Two separate OpenAI Dot agents checked the ideal and arbitrary-family minima, the elementary pairing, the Hamming-ball counterexamples, the complement identity and scope of Questions 3 and 4. One independently enumerated the small unrestricted cases.
