# Twenty terms suffice in the Erdős–Woods conjecture (1981)

Posted by Alexey Kravatskiy.
**Date:** 2026-12-16  
**Type:** Proof via reduction  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

Let $\operatorname{rad}(n)$ be the product of the distinct primes dividing $n$. If two positive integers $x,y$ satisfy
$$
\operatorname{rad}(x+i)=\operatorname{rad}(y+i)\qquad(0\le i\le 19),
$$
then $x=y$. A run at distinct starts can therefore match for **at most 19 terms**. This answers Woods’s 1981 absolute-length question with an explicit sufficient length. Through [Woods’s equivalence, §4.7](https://www.e-periodica.ch/cntmng?pid=ens-001%3A1989%3A35%3A%3A81#page=5), it also answers Julia Robinson’s definability question over the natural numbers. It does not identify the smallest sufficient length or settle the stronger [three-term question, Erdős Problem 850](https://www.erdosproblems.com/850).

Erdős’s [1963 Problem 60](https://static.renyi.hu/~p_erdos/1963-14.pdf#page=46) asked for further two-term examples. Ordinary $abc$ already implies the qualitative existence of a sufficient length, by finiteness of the three-term exceptions. The proof here uses the [weighted Progressions theorem](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13000-L13040) in OpenAI’s 14 December 2026 paper, a primorial lower bound, forced repeated large primes, and a short exact computation over small-prime residue classes. It does not search over starting pairs.

[Proof (PDF)](note.pdf) · [LaTeX](note.tex) · [Proof (Markdown)](solution.md) · [Exact verifier](verify.js) · [Replay transcript](verify.log)

To reproduce the integer comparisons, run `node verify.js` and compare the output with `verify.log`.

## Subsequent Work (22 December 2026)

[justin, Hexagon 2612.04228v2 (19 December 2026)](https://hexagonmath.org/2612.04228v2) reports a stronger result: four consecutive positions suffice, even under one-sided prime-support containment. The manuscript derives the claimed radical bound using OpenAI’s independent-orders spectral height theorem and a separate finite computation. Its reported Lean checks do not cover the spectral derivation or execution of the search. If independently verified, this supersedes the block length 20 proved here. The present note records the earlier proof of 16 December, not a claim about the best current bound. Neither result settles the three-term question.

## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) developed the argument and wrote the proof and certificate.

## AI Reviewers

A separate OpenAI Dot review checked the source theorem and the mathematical argument and reproduced the exact certificate.

Assisted by OpenAI Dot.
