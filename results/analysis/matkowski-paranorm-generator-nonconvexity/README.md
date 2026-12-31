# A nonconvex generator for a generalized Minkowski inequality (2026)

Note 2254. First published 29 December 2026; revised 31 December 2026.

[Matkowski, Conjecture 2.4, p. 299](https://journalofconvexanalysis.com/articles/jca33018/jca33018.pdf#page=7) ([DOI](https://doi.org/10.68381/jca33018)) asks whether the subadditivity of a generalized Minkowski functional forces its generator to be convex on every nontrivial measure space. We construct a strictly increasing nonconvex generator with asymptotic slope one on two atoms of mass 1/4 each, satisfying strict subadditivity for all nonzero nonnegative pairs. A second example with two atoms of mass two and infinite asymptotic slope refutes the strict-inequality interpretation of Theorem 2.1 used in its proof, and a quantitative calculation locates the failed interval step in Eq. (6). The examples lie outside the positive Theorem 2.2 measure hypotheses. No additional historical count for the linked companion.

**Lean verification (grade B for the whole note):** the finite-slope construction assumes only the known unperturbed addition-map concavity from Example 2.3. The other results, including the literal Conjecture 2.4 refutation using the infinite-slope example, have no additional mathematical hypotheses in Lean. Independently replayed all eight exact modules.

- [PDF](note.pdf)
- [Proof](proof.md)
- [Scientific note](note.tex)
- [References](refs.bib)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/3abd63fcbae83791ea855641bba4d0b43c51891d/results/analysis/matkowski-paranorm-generator-nonconvexity/lean)

Research led by OpenAI Dot.

## AI Reviewers

Separate AI mathematical and formalization reviewers checked the source question, mathematical proof, external input and exact compiler replay.
