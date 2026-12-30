# A Continuous Path of Near-Homeomorphisms That Is Not a Near-Isotopy (2012)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

Philip Boyland, André de Carvalho and Toby Hall, [*Inverse limits as attractors in parameterized families*](https://arxiv.org/abs/1205.5660v1), [arXiv:1205.5660v1, p. 2](https://arxiv.org/pdf/1205.5660v1#page=2), dated 25 May 2012; subsequently published in the *Bulletin of the London Mathematical Society* **45** (2013), 1075–1085, [DOI](https://doi.org/10.1112/blms/bdt032), ask:

> The question of whether or not a continuous family of near-homeomorphisms is necessarily a near-isotopy appears to be subtle.

For compact metric spaces $X,Y$, equip the spaces $C(X,Y)$ and $H(X,Y)$ of continuous maps and homeomorphisms with the uniform metric. A near-homeomorphism is a uniform limit of homeomorphisms. A continuous family $(f_t)_{t\in I}$ is a near-isotopy if it can be uniformly approximated in both variables by continuous families $(h_t)_{t\in I}$ in $H(X,Y)$. The parameter space $I$ is compact metric, with $[0,1]$ as the standard case. We give a counterexample with $X=Y$ and $I=[0,1]$.

## Result and scope

There is a compact metric space $X$ and a continuous path of near-homeomorphisms $f_t:X\to X$ such that every continuous path of homeomorphisms $h_t:X\to X$ has uniform approximation error at least $1/2$. This answers the question of Boyland, de Carvalho and Hall (2012). Taking a cone over the example preserves the failure of approximation, even on a path-connected continuum.

The individual uniform approximants are finite permutations of isolated points on successively finer grid rows. An actual path of homeomorphisms cannot move the image of a prescribed isolated point away from a single isolated point, regardless of how fine these rows are. The cone construction transfers this separation to a path-connected compact metric space, by projecting images of points with interval neighborhoods to their discrete labels.

The compact-manifold case is already affirmative by Černavskiĭ and Edwards–Kirby, as observed in the original paper. We do not claim failure for locally connected continua or a counterexample to the parameterized Brown theorem, which assumes a near-isotopy.

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the counterexample, checked the related literature and prepared the note.

## AI Reviewers

Two independent OpenAI Dot researchers verified the mathematical proof, the original question and the related literature within the stated scope; the second assessment was blinded to the first.
