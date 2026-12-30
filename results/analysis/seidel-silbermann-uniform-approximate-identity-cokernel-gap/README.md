# A uniform approximate identity with a strict cokernel gap (2011)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

Markus Seidel, [*On some Banach Algebra Tools in Operator Theory*](https://d-nb.info/1214243320/34#page=30), dissertation submitted 6 October 2011, p. 20, asks:

> Are there a Banach space $X$, a uniform approximate identity $\mathcal P$ and an operator $A\in\mathcal L(X,\mathcal P)$ which is normally solvable, and fulfills $\dim\ker A<\infty$ and $\dim\operatorname{coker} A|_{X_0}<\dim\operatorname{coker} A$?

The question is repeated by Seidel and Silbermann in [*Banach algebras of operator sequences*](https://doi.org/10.7153/oam-06-28), Operators and Matrices 6(3) (2012), 385–432, [p. 401](https://files.ele-math.com/articles/oam-06-28.pdf#page=17). Here $X_0=\{x:\|(I-P_n)x\|\to0\}$, and normal solvability means closed range.

## Result and scope

Let $q:\ell^\infty\to\ell^\infty/c_0$ be the quotient map. The translates of the indicator of the positive squares span an isometric copy of $c_0$ in this quotient, because their supports have pairwise finite intersections. The inverse image $X$ of this copy is separable, closed and invariant under the unilateral right shift. On $X$ the shift $A$ is a Fredholm isometry of index $-2$, whereas on $X_0=c_0$ its restriction has index $-1$. Coordinate truncations give a uniform approximate identity with norm-one finite-rank projections.

This answers the exact existence question without any additional hypotheses. The equality under the $\mathcal P$-dichotomy and its sufficient conditions in the original article remain valid. The earlier conditional equivalences of [Seidel–Silbermann (2009)](https://doi.org/10.1016/j.laa.2008.10.021), and the later conditional and whole-sequence-space results, including [Hagger (2016)](https://doi.org/10.15480/882.1272), are credited. No classification of all spaces with the dichotomy is claimed.

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the mathematical proof, the exact original question and the related literature within the stated scope. No formalization or human review is claimed.
