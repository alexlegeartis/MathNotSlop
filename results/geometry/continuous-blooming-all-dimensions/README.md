# Continuous Blooming of Convex Polytopes in All Dimensions (2003)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

[Full proof](proof.md) · [PDF](note.pdf) · [LaTeX source](note.tex) · [Citation](CITATION.bib)

## Original question

A continuous blooming rigidly unfolds a cut polyhedral boundary without self-intersection of the interior and without closing any of its uncut hinges. Miller and Pak asked whether one exists in the original ambient space.

> “Every convex polyhedral boundary has a continuous blooming.”
>
> Ezra Miller and Igor Pak, [Conjecture 9.11, p. 45 of the 2003 preprint](https://arxiv.org/pdf/math/0312253v1#page=45); [Conjecture 9.12, p. 386 of the 2008 journal version](https://link.springer.com/content/pdf/10.1007/s00454-008-9052-3.pdf#page=48).

## Result

Yes. In every dimension, the source unfolding of every convex polytope can be flattened in its original ambient space by opening its uncut hinges one at a time. This uses exactly the cuts of the source unfolding. The theorem also applies to connected unbounded convex polyhedral boundaries; it does not assert that every given unfolding blooms.

## Related Work

[Demaine et al. (2011), Theorem 2](https://doi.org/10.1007/s00373-011-1024-3), proved the source-unfolding result in three dimensions. The higher-dimensional question was also posed at the [2007 AIM workshop](https://aimath.org/pastworkshops/polyhedralcomb.html). [Barish's 2026 counterexample](https://github.com/RBarish-UTokyo/Durer-Counterexample-Lean4) concerns cuts along original edges only.
