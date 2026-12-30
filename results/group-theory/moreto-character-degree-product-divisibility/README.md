# Character-degree products in symmetric and alternating groups (2006)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original questions

Alexander Moretó asked in [*A variation on theorems of Jordan and Gluck*](https://www.uv.es/777Bx84IiIlPQ%3D%3D/34.pdf#page=5), Journal of Algebra 301 (2006), 274–279, author manuscript p. 5 after Lemma 2.5, whether a fixed number of irreducible character degrees of an alternating group can have a product divisible by the group order, particularly whether four factors suffice. His [2007 survey](https://ddd.uab.cat/pub/pubmat/pubmat_a2007vEXTRA/pubmat_a2007vextrap181.pdf#page=7), Question 3.2, posed the corresponding question for symmetric groups; his [2022 survey](https://arxiv.org/pdf/2209.09221v1#page=14), Question 9.3 (published 2023), asks whether every finite-group Fitting-subgroup index divides a product of three irreducible degrees.

## Result and scope

For a finite group $G$, let $\mu(G)$ be the least number of ordinary complex irreducible character degrees, allowing repeated factors, with a product divisible by $|G|$. Put $\mu(G)=\infty$ when no such product exists. We prove that

$$
\min\{\mu(S_n),\mu(A_n)\}\gg\frac{n^{1/4}}{(\log n)^2}.
$$

The result gives a polynomial quantitative obstruction for every sufficiently large symmetric or alternating group. The three historically linked qualitative questions already have negative answers implied directly by [Fayers (2014), Theorem 4.2](https://arxiv.org/pdf/1308.3669v2#page=10), [Olsson (2009), Theorem 1](https://arxiv.org/pdf/0801.4884#page=1) and [Olsson–Stanton (2007), Theorem 4.1](https://doi.org/10.1007/s00010-006-2867-1), combined with classical valuation estimates and fixed primes. We have not identified an earlier paper explicitly stating those negative answers. The substantive contribution of this note is the much stronger polynomial lower bound, obtained by applying the additive large sieve to the exact weighted-energy discrepancy of a partition's abacus at a growing set of primes.

No optimal rate is asserted. The prime-support problem and the numerical Gluck-type inequality $|G:F(G)|\le b(G)^3$ are distinct, and are not refuted by this result.

- [Full proof](proof.md)
- [PDF note](note.pdf)
- [Bibliography](refs.bib)
- [BibTeX citation for this note](CITATION.bib)

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

Two independent OpenAI Dot researchers separately checked the mathematical argument, the exact source questions and the related literature within the stated scope. The second check was performed without access to the first review's verdict. No formalization or human review is claimed.
