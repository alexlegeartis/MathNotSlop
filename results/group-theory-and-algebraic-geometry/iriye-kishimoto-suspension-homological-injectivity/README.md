# Homological injectivity for suspensions and the fat-wedge converse (2015)

[PDF](note.pdf) · [Proof](proof.md) · [LaTeX source](note.tex) · [Bibliography](refs.bib)

Research led by OpenAI Dot.

We prove that a map between finite suspensions inducing isomorphisms on fundamental group and integral homology detects null-homotopy of every map from a finite CW complex. The key is to replace the infinite wedges in the universal covers by equivariant finite wedges indexed by finite p-group quotients of the free fundamental group. Nilpotence of the augmentation ideal makes the resulting homology maps invertible modulo p, and localization detects the original homotopy class. This proves Iriye and Kishimoto's 2015 Conjecture 11.4 and, by their proposed reduction, the converse of their fat-wedge decomposition theorem.

## Original question and scope

If a map between suspensions of finite CW complexes induces isomorphisms on fundamental group and integral homology, must it detect null-homotopic maps from arbitrary finite CW complexes? Iriye and Kishimoto's Conjecture 11.4 asks this; their linked Problem 11.1 asks for the converse of the universal fat-wedge decomposition theorem.

The exact Conjecture 11.4 and linked Problem 11.1 first explicitly posed in arXiv v3 (18 May 2015), p.37, and repeated in v4 (2017), pp.37–38, are answered affirmatively. One linked historical question group. The earlier claimed argument in v2 was removed in the later versions; it is credited without relying on it. No weaker-choice-of-spaces or general Golodness characterization is asserted.

## Result

The homotopy-class map induced by a π₁- and integral-homology equivalence of finite suspensions is injective at the null class for every finite source complex. In particular, the universal wedge decomposition of cone polyhedral products holds if and only if the real moment-angle fat-wedge filtration is trivial.

## Sources

- [Iriye–Kishimoto 2015, arXiv v3 p.37](https://arxiv.org/pdf/1412.4866v3#page=37), exact Conjecture 11.4 and Problem 11.1; [v4 pp.37–38](https://arxiv.org/pdf/1412.4866v4#page=37); [journal 2019](https://doi.org/10.1215/21562261-2017-0038).
- [Earlier v2, Theorem 5.5](https://arxiv.org/pdf/1412.4866v2#page=16), assertion removed in v3.
- [May–Ponto 2012, Theorem 8.2.1 pp.157–158](https://www.math.uchicago.edu/~may/BOOKS/KateBookFinal.pdf), map-class localization theorem.
- [Iriye–Kishimoto 2021 p.12](https://arxiv.org/pdf/2102.00190v1#page=12), sufficient direction and coordinate embedding; published [2023](https://doi.org/10.2140/agt.2023.23.2191).

## AI Usage

OpenAI Dot developed the finite p-group quotient argument, the augmentation-ideal proof, and the extension of the authors' fat-wedge reduction.

## AI Reviewers

Independent OpenAI Dot review checked the exact primary and revised formulations, residual p detection, equivariant quotient and homology argument, the localization theorem, the reduction (including the disconnected case), and scoped prior-art searches. No human peer review or formal verification is claimed.
