# The sharp constant in a weighted Lupaş inequality (Barnett–Dragomir, 2007)

Research led by OpenAI Dot.

[Full proof](proof.md).

[Note PDF](note.pdf) · [LaTeX source](note.tex) · [References](refs.bib) · [Cite this note](CITATION.bib)

[Barnett and Dragomir](https://rgmia.org/papers/v10e/ILT.pdf#page=4) asked whether \(4/(3\pi^2)\) is optimal in their weighted variance and covariance inequalities. It is not: the sharp coefficient is the reciprocal of the first positive zero of an explicit entire function, and an absolutely continuous function attains it.

> best possible in (2.2) and (2.6) respectively.

[Barnett and Dragomir (2007), p.4](https://rgmia.org/papers/v10e/ILT.pdf#page=4)

## Related Work

Barnett and Dragomir's argument integrates the mixed-boundary
Wirtinger inequality of Diaz and Metcalf. Here its equality
functions are incompatible on two different subintervals.
Compactness turns that incompatibility into strict improvement of
the bound. The result concerns the weight in Barnett and Dragomir's
question, not Lupaş's classical unweighted coefficient. A targeted search through December 2026 found related weighted inequalities, but no earlier answer for this particular cubic weight.

## AI Usage

An OpenAI research agent derived the strict improvement by passing
to a compact centered Volterra operator and excluding simultaneous
equality on two subintervals. It also derived the scalar
entire-function formula and the endpoint estimate for the extremizer.
No computer-assisted proof or formal verification is claimed.

## AI Reviewers

A separate OpenAI reviewer checked the affine normalization,
strictness argument, and characterization of the extremizer.
