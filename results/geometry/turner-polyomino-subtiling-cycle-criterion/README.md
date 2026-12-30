# A Finite Cycle Criterion for Subtilings of Polyomino Strips (2016)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

Jacob Turner, [*On Subpackings of Polyomino Packings*, Question 1, p. 1 (2016)](https://arxiv.org/pdf/1602.05784v1#page=1):

> Given a finite set of polyominoes $L$, find $\beta_n(L)$

The threshold governs when every height-$n$ tiling can be rearranged into two positive-width rectangular tilings of the same tile multiset; infinity is allowed. The final [Definition 1.2, p. 2](https://arxiv.org/pdf/1602.05784v3#page=2) uses the strict convention $m>\beta_n(L)$ and includes independently rotatable copies. [Section 6, p. 15](https://arxiv.org/pdf/1602.05784v3#page=15) asks whether any rectangular library is not strongly $n$-Noetherian.

## Result

Let $K$ be the cone of tile-count vectors of all simple cycles in the root component of the finite strip graph and $K_o$ the cone for cycles through its empty boundary state. Then
$$
\beta_n(L)<\infty\quad\Longleftrightarrow\quad K=K_o.
$$
When finite, let $V,E$ be the vertex and edge counts and $D_c$ an integer clearing the rational representation of each cycle weight by root-cycle weights. The explicit atom-width bound
$$
V\left(E+\sum_c(D_c-1)\right)
$$
gives a terminating exact enumeration. Every rectangular library has finite threshold, even with row-preserving moves. Independent rotations and reflections, including libraries not closed under orientations, also have exact finite decision procedures. Classical automata, cone principles and Presburger decidability are credited. One linked question, no complexity or two-direction fault claim.

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot reviewer checked the original formulations, mathematics, related work and scope.
