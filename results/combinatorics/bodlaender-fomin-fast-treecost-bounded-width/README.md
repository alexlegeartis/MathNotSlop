# Bounded Width of Fast-Cost Optimal Tree Decompositions (2002)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

Hans L. Bodlaender and Fedor V. Fomin, [*Tree decompositions with small cost*](https://www.cs.au.dk/~gerth/alcom-ft/TR/ALCOMFT-TR-02-14.html), ALCOM-FT Technical Report 02-14 (May 2002), §7, p. 16, Conjecture 29 ([PostScript](https://www.cs.au.dk/~gerth/alcom-ft/TR/ALCOMFT-TR-02-14.ps.gz)), and the [journal version](https://fedorvf.github.io/articles/2005/2005b.pdf#page=9), *Discrete Applied Mathematics* 145 (2005), 143–154, [doi:10.1016/j.dam.2004.01.008](https://doi.org/10.1016/j.dam.2004.01.008), §7, p. 151, Conjecture 26, ask:

> Let $f$ be a fast function. There exists a function $g_f$, such that for all graphs $G$ of treewidth at most $k$, $tc_f(G)=tc_{f,g_f(k)}(G)$.

Here a function $f:\mathbb N\to\mathbb R^+$ is *fast* if $f(i+1)\ge 2f(i)$ for every $i$. The cost of a finite tree decomposition is the sum of $f$ evaluated at its bag cardinalities. The quantity $tc_f$ minimizes this cost over all decompositions; $tc_{f,w}$ restricts the width to at most $w$. The conjecture allows $w>k$. The authors establish the special case of treewidth at most two and exhibit a cograph for which optimal cost and optimal width cannot be attained together.

## Result and scope

Every finite graph of treewidth at most $k$ admits a minimum-cost tree decomposition of width at most $4k+6$ for any fast bag-cost function $f$, meaning $f(i+1)\ge 2f(i)$. We split the decomposition along a minimum separator and contract redundant separator-only bags. This gives a pointwise additive-cost comparison and a strict decrease whenever a positive-cost decomposition contains an oversized bag. The bound is uniform in $f$ and proves the conjecture of Bodlaender and Fomin formulated in their 2002 report and 2005 article.

**Theorem.** For every finite nonempty graph $G$ of treewidth at most $k\ge0$ and every fast nonnegative bag-cost function $f$, a minimum-$f$-cost tree decomposition has width at most $4k+6$. Thus $g_f(k)=4k+6$ is valid uniformly in $f$. If $f$ is positive on positive sizes, every optimum has this bound.

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the proof, the original question and the related literature within the stated scope. No formalization or human review is claimed.
