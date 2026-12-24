# Packing Maximal Antichains in Distributive Lattices

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.

Duffus asked for the exponential growth rate of the minimum Boolean-lattice fibre size at [Oberwolfach in 1991, p. 17](https://oda.mfo.de/bitstream/handle/mfo/579/full-text.pdf?isAllowed=y&sequence=1#page=17). [Duffus and Sands (2001)](https://doi.org/10.1017/S144678870000238X) conjectured uniform power bounds for the minimum fibre size (Conjecture 1, p. 339) and for the number of disjoint maximal antichains (Conjecture 4, p. 349).

Every finite distributive lattice on \(N\) elements has at least \(C N^{1/17}\) pairwise disjoint maximal antichains; its minimum fibre size \(f\) satisfies \(f^3+f\ge 2N\). In the Boolean lattice, \(f(B_n)=\Theta(2^{n/2})\). The proof chooses a maximal intersecting family to avoid used ideals. If this test fails, the support is the union of two codes of those ideals.

This determines the Boolean exponential base, not the exact Lonc–Rival minimum. The majority construction and earlier Boolean estimates are credited in the note.

- [Proof PDF](note.pdf)
- [LaTeX source](note.tex)
- [References](refs.bib)
- [Citation](CITATION.bib)

[Proof](proof.md)

**Additional result, 24 December 2026.** [Conjecture 2(a), p.339](https://doi.org/10.1017/S144678870000238X) is false: a 15-element distributive sublattice has minimum fibre 9, while its 17-element parent has minimum fibre 8. The gap can be arbitrarily large by ordinal sums. Conjectures 2(b), 2(c), and 3 remain unaddressed. AI Usage: OpenAI Dot found and simplified the explicit certificates; an independent OpenAI reviewer checked them.
