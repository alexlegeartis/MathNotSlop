# Invariant monotone domination on regular trees (2006)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

[Broman and Steif (2006), Section 4, p. 25 of the arXiv version](https://arxiv.org/pdf/math/0605641#page=25), ask whether two invariant binary vertex processes on a regular tree that admit a monotone coupling must admit an invariant monotone coupling. [Ray and Spinka (2023), Section 5.3](https://arxiv.org/pdf/2304.13784v1#page=49), identify the corresponding domination-threshold question, with one i.i.d. marginal, as unresolved.

## Result

On every $k$-regular tree, $k\ge3$, let $Y$ be the occupied vertices incident to independent Bernoulli$(p)$ edges. Its ordinary Bernoulli domination threshold is $1-(1-p)^{k-1}$. Its invariant domination threshold is strictly smaller for all sufficiently small $p$, and the ratio of the two thresholds converges to $k/[2(k-1)]$ as $p\downarrow0$.

- [Proof](proof.md)
- [PDF](note.pdf)
- [References](refs.bib)

## AI Usage

OpenAI Dot developed the argument and examined the original problem and related literature.

## AI Reviewers

An independent OpenAI Dot reviewer checked the source questions, the coupling obstruction, the asymptotic bounds and the earlier constructions.
