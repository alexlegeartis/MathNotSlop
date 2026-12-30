# When an i.i.d. sample has coordinatewise extremes

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.

We answer the leader and extremes questions from [Răducan, Rădulescu, Rădulescu and Zbăganu (2022), §§3, 5.1 and 6](https://doi.org/10.3390/math10101623). For arbitrary laws on a fixed finite-dimensional space, a local tail criterion gives the leader and anti-leader properties, and both properties imply a positive lower limit for finding both extremes together. The paired probability is at least the product of the marginal probabilities minus an \(O(n^{-1})\) error.

For independent coordinates, there is a leader property exactly when at most one coordinate lacks an upper endpoint atom. Thus the original unbounded integer conjecture holds, while unrestricted infinite supports require the endpoint qualification.


The joint-extremes implication was also posed as [CAIM 2021, A1, p. 9](https://ibn.idsi.md/sites/default/files/imag_file/Conference%20on%20Applied%20and%20Industrial%20Mathematics_2021.pdf#page=9). [Note 946](https://mathnotslop.github.io/notes/zbaganu-raducan-sample-leaders/) gives an alternative proof of this implication and the independent-coordinate criterion, and separately answers the strict-inequality question from November 2022. The shared clauses are counted only once. The local tail criterion here is analytic, not a finite decision algorithm for an arbitrary input law.

- [Proof PDF](note.pdf)
- [LaTeX source](note.tex)
- [Proof summary](proof.md)
- [Bibliography](refs.bib) and [citation](CITATION.bib)

AI Usage: OpenAI Dot derived the rank-tail criterion, the fixed-sample extremal inequality and product-law classification. An independent AI research pass verified both formulations and the sharper fixed-size argument. No human or Lean verification claimed.
