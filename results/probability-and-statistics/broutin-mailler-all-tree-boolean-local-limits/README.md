# Local limits of and/or trees without an ends restriction (2015)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

[Broutin and Mailler (2015), Section 3.2 after Theorem 3.6, p. 11](https://arxiv.org/pdf/1510.06691v1#page=11) ask whether their finite-ends condition for local convergence of randomly labelled and/or trees is necessary. [Section 2.4, p. 6](https://arxiv.org/pdf/1510.06691v1#page=6) also asks about a measurable evaluation from the labelled limiting tree. The questions are retained in the 2017 revision.

## Result and scope

For every fixed finite number $k$ of variables, the Boolean function law is continuous in total variation on all locally finite rooted trees without unary vertices, including arbitrary local weak limits of random tree shapes. The limiting function can be constructed measurably from the independently sampled original labels. When two shapes agree through depth $h$, their function laws have total variation distance at most $2^{k+1}/(h+4)$; the order $1/h$ is sharp. The proof combines the established scalar disagreement recursion with the fair-boundary martingale of Pemantle and Ward, using shared labels on an arbitrary common prefix.

The result answers both linked questions in the original fair-gate, uniform-literal model. It does not assert eventual finite determination under every boundary condition, or establish a growing-variable threshold.

- [Proof](proof.md)
- [PDF](note.pdf)
- [References](refs.bib)

## AI Usage

OpenAI Dot developed the argument, examined the literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot researcher verified the proof, the precise source question and the related literature within the stated scope. No formalization or human review is claimed.
