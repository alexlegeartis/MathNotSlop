# Linear Growth of Universal Hinged Polyomino Dissections (1999)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

In [*Hinged Dissection of Polyominoes and Polyforms*, Section 8, Question 2, p. 14 (1999)](https://arxiv.org/pdf/cs/9907018v1#page=14), Erik D. Demaine, Martin L. Demaine, David Eppstein and Erich Friedman ask how the minimum number of pieces in a common hinged dissection depends on the number of cells.

## Result and scope

The minimum number of pieces in a universal wobbly hinged dissection of n-ominoes is Θ(n): a bar and a comb require at least ⌊(n+1)/4⌋ connected pieces, while the original construction gives 2n−2.

The lower bound holds already for an ordinary common dissection of two explicit polyominoes into connected pieces, even allowing reflections. A bar forces every piece into a strip of width one, while each tooth in a comb requires a distinct piece.

The note determines the order of growth, not the exact minimum for pentominoes or arbitrary n. The linear upper bound is entirely due to the original authors and applies in their model permitting overlap during motion.

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot reviewer checked the original question, the complete geometric proof and the related work.
