# Spectrally bounded surjections from finite factors (2008)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original questions

Martin Mathieu's [*A collection of problems on spectrally bounded operators*](https://arxiv.org/abs/0810.2673v1) (2008 preprint, 2009 journal article) asks in [Problem 4](https://arxiv.org/pdf/0810.2673v1#page=10) whether a spectrally bounded linear surjection $T$ from a finite von Neumann factor onto a semisimple unital Banach algebra necessarily takes the identity to a nonzero scalar multiple of the identity. [Problem 6](https://arxiv.org/pdf/0810.2673v1#page=13) asks for a full characterization of unital spectrally bounded surjections of a type $\mathrm{II}_1$ factor onto itself. The latter question was posed again in [2013, Question 10](https://matematicas.unex.es/~extracta/Vol-28-2/28B2Berm.pdf#page=6) and [2016, Problem 2.6](https://doi.org/10.7494/OpMath.2016.36.6.787).

## Result and scope

Let $A$ be a nonzero finite von Neumann factor and $B$ a nonzero semisimple unital complex Banach algebra. Every complex-linear spectrally bounded surjection $T:A\to B$ satisfies $T(1)=d1_B$ with $d\ne0$. If $A$ is of type $\mathrm{II}_1$ with normalized trace $\tau$, either $B=\mathbb C1_B$ and $T=d\tau(\cdot)1_B$, or
$$
T(a)=\alpha J(a)+(d-\alpha)\tau(a)1_B,
$$
where $J:A\to B$ is a unital Jordan isomorphism and $\alpha,d$ are nonzero complex scalars. Conversely, these maps are spectrally bounded surjections.

This answers the two linked original questions, with the complex parameter understood as in the 2008 and 2013 formulations. The proof uses a bilinear factorization restricted to the trace-zero hyperplane, then a second factorization, a commuting functional identity and a spectral resolvent argument. It does not impose normality, positivity, injectivity, or a $C^*$-structure on the codomain. Earlier spectral-isometry, invertibility-preserver, no-trace and matrix results are credited as distinct.

- [Full proof](proof.md)
- [PDF note](note.pdf)
- [Bibliography](refs.bib)
- [BibTeX citation for this note](CITATION.bib)

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the mathematical proof, the exact source questions and the related literature within the stated scope. No formalization or human review is claimed.
