# Corner-peelable classes without minimum-degree corner peelings (2012)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

Benjamin I. P. Rubinstein and J. Hyam Rubinstein, [*A Geometric Approach to Sample Compression*](https://www.jmlr.org/papers/volume13/rubinstein12a/rubinstein12a.pdf), *Journal of Machine Learning Research* 13 (2012), 1221–1261, after Example 13 on [p. 1238](https://www.jmlr.org/papers/volume13/rubinstein12a/rubinstein12a.pdf#page=18), ask:

> An interesting question is if a class has a corner-peeling scheme, does it always have a min-peeling scheme which is also a corner-peeling scheme?

The authors identify this with Question 50. Related formulations occur as Question 46 of their [2008 conference paper](https://colt2008.cs.helsinki.fi/papers/88-Rubinstein.pdf#page=12) and Question 47 of [arXiv:0911.3633v1](https://arxiv.org/pdf/0911.3633v1#page=35). The narrower maximum-class interpretation is not addressed here.

## Result and scope

A finite, convex-realizable ample concept class of VC dimension three admits a corner peeling but no corner peeling that removes a vertex of minimum degree at each step. The class consists of two disjoint three-dimensional cubes and a connecting vertex. Its unique vertex of minimum degree is not a corner, yet peeling the two cubes in decreasing order of subset cardinality succeeds. This refutes the conditional question explicitly formulated by Rubinstein and Rubinstein in 2012 for classes admitting a corner peeling, without deciding its restriction to maximum classes.

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the proof, the original question and the related literature within the stated scope. No formalization or human review is claimed.
