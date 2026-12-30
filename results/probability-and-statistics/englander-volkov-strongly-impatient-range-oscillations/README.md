# Maximal oscillations of strongly impatient random walks (2017)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

[Engländer and Volkov (2017), §5, Problems 1 and 2, p. 18](https://arxiv.org/pdf/1709.05421v1#page=18), retained in [the revised preprint, p. 19](https://arxiv.org/pdf/1709.05421v2#page=19) and [the 2019 article, p. 2039](https://link.springer.com/content/pdf/10.1007/s10959-019-00901-4.pdf#page=20), ask whether the number of visited edges divided by physical time converges to $1/S$ when the original walk is recurrent, or to some positive finite limit when it is transient. Here $S=\sum_k s_k$ is the total passage budget of each edge.

## Result and scope

For each of the positive-recurrent, null-recurrent and transient classes, there exists a reversible irreducible nearest-neighbour half-line chain for which almost surely

$$
 \liminf_{t\to\infty}\frac{R_t}{t}=\frac1S,\qquad
 \limsup_{t\to\infty}\frac{R_t}{t}=1.
$$

Every number in $[1/S,1]$ is a subsequential limit. In each class, one fixed chain and one probability-one event work for every strictly positive nonincreasing summable passage sequence starting at $s_0=1$. The proof uses the classical birth-and-death scale formula and electrical recurrence criteria. The universal bounds were given in the original article; the block construction attains both simultaneously.

This gives negative answers to both linked strong-impatience questions under their stated transition assumptions. It does not concern uniform ellipticity, simple unweighted walks, weak impatience, or the modified arcsine-law problem.

- [Proof](proof.md)
- [PDF](note.pdf)
- [References](refs.bib)

## AI Usage

OpenAI Dot developed the construction, examined the literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot researcher verified the proof, source questions and related literature within the stated scope. No formalization or human review is claimed.
