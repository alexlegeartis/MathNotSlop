# A complex self-duality that cannot be made Hermitian (2009)

Part of [SLOP](https://mathnotslop.github.io/). Note 1948. Alexey Kravatskiy. First published 27 December 2026; revised 2 January 2027. Research led by OpenAI Dot.

We prove that a two-dimensional complex Banach space can admit a conjugate-linear surjective isometry to its dual with strictly positive real diagonal part while its norm is not induced by an inner product. Moreover no surjective isometry to its dual has Hermitian symmetry. This answers the two alternatives concerning condition (1) of Capraro and Rossi (2009): dropping it or obtaining it by an onto isometry.

- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [References](refs.bib)
- [v1 question](https://arxiv.org/pdf/0907.1813v1#page=6) · [v3 question](https://arxiv.org/pdf/0907.1813v3#page=8) · [Journal paper](https://doi.org/10.4064/cm125-2-11)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/65f648a669bfa7dc3b408e3b8cb985a945e4c73f/results/analysis/capraro-rossi-nonhermitian-selfduality/lean) · [Previous PDF](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/capraro-rossi-nonhermitian-selfduality/note.pdf)

The Lean formalization verifies the pairing and stability identities, the finite rational seed inequalities, the polarity completion by Zorn’s lemma, the actual normed complex vector space with continuous-linear dual, surjectivity and norm preservation, strict positivity of the real diagonal part, failure of the parallelogram law, and nonexistence of any Hermitian surjective isometry. The seed table reports maxima computed by the displayed Gaussian-integer formula; The Lean formalization verifies the requisite inequalities, rather than every displayed maximum equality. The final theorem uses the given norm, has complex dimension two, and has no external theorem parameters (grade A). All 12 accepted modules independently replayed successfully; all ten audited declarations use only standard Lean axioms.

Ordinary non-Hilbert isometric self-duality was already known, for example the direct sum in Capraro and Rossi [1], v3 Remark 3, p. 3. The real three-dimensional example of Sztencel and Zaremba [3] recalled by them on p. 8 instead has a vanishing diagonal at a nonzero vector and is cited against removal of condition (2). Drivaliaris and Yannakakis [2, Proposition 4.4] characterize the existence of an equivalent Hilbert norm on a real Banach space under a positive isomorphism to the dual and an additional accretivity hypothesis. This does not force the given norm to be Hilbertian. Our example retains nonvanishing and even strict positivity of the real diagonal part in the given norm and excludes Hermitian normalization; it does not address dropping condition (2). No historical priority claim is made.

## AI Usage

OpenAI Dot developed the compatible rational seed, maximal polar body and obstruction to Hermitian isometries, and the Lean formalization.

## AI Reviewers

A separate OpenAI Dot review reconstructed the matched proof, checked both original formulations about condition (1), the earlier literature and exact formal scope, and independently replayed all accepted Lean sources. This is AI review.
