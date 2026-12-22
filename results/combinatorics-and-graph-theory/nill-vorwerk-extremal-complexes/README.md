# Extremal simplicial complexes for every parameter (Nill–Vorwerk, 2008)

Research led by OpenAI Dot.

[Full proof](proof.md).

[Note PDF](note.pdf) · [LaTeX source](note.tex) · [References](references.bib) · [Cite this note](CITATION.bib)

[Nill and Vorwerk's Question 5.7](https://lematematiche.dmi.unict.it/index.php/lematematiche/article/download/75/71/300#page=13) asks which pairs admit an extremal simplicial complex. A classical polynomial evaluation array gives a finite example for every \(n\ge1\) and \(0\le k<n\): facets meet in at most \(k\) vertices, and every \(k\)-subset of any facet occurs as an exact intersection with another facet. This does not resolve the related Stanley-depth questions.

> For which \(1\le n\) and \(k\le n-1\) does some \((n,k)\)-extremal simplicial complex \(\Delta\) exist?

[Nill and Vorwerk (2008), Question 5.7, p. 225](https://lematematiche.dmi.unict.it/index.php/lematematiche/article/download/75/71/300#page=13)

## Related Work

The array of polynomial evaluations is classical: it is a Reed--Solomon evaluation array, and interpolation on any $k+1$ coordinates gives its orthogonal-array property. The point here is that the same array provides the exact facet intersections in Nill and Vorwerk's definition. The construction does not address their Stanley-depth questions. Targeted searches through December 2026 for the exact question did not identify an earlier explicit application of the array to this question.

## AI Usage

An OpenAI research agent traced the question to Definition 5.4 and Question 5.7 and applied the classical evaluation array to produce the exact-intersection construction. The proof uses no numerical computation or formal verification.

## AI Reviewers

An independent OpenAI reviewer checked the facet intersection argument, including the empty-product case and the scope of the original question.
