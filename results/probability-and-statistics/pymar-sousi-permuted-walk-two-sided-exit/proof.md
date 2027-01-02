Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 1627

# An odd-radius family of slow permuted random walks (2013)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 26 December 2026; revised 2 January 2027.

## Abstract

We give a single fixed-permutation formula attaining two-endpoint mean exit time $n(n+1)$, instead of the identity value $n^2$, at every odd positive radius $n$. The original identity-maximization question, communicated by Yuval Peres and recorded by Pymar and Sousi (2013), was refuted earlier by Zixuan He on 10 December 2026. The uniform odd-radius family is a companion to this prior solution, not a new resolution of the original question. We prove the exact means by a bounded-potential argument and make no firstness or maximization claim.

Let \(n\ge1\). Given a fixed permutation \(\sigma\) of the signed integer interval \([-n,n]\), start the walk at zero and at an interior state \(x\) apply the permutation to \(x-1\) or \(x+1\), each with probability one half. At a boundary the source uses reflection: replace an outward proposal by the boundary itself, then apply the permutation. We ask about the *first actual hit* of either boundary after applying the permutation, as in Pymar and Sousi [3], Section 4, pp. 9–10 of the 2013 preprint (pp. 194–195 in the 2014 journal version). They explicitly say Yuval Peres communicated the question and they could not trace its origins. It is not the first time a proposal reaches the boundary. Their Section 4 asks for the identity bound; Remark 4.1 gives a universal upper bound \(4n^2+6n+2\), but asks for the sharper identity bound \(n^2\).

The original assertion that the identity maximizes this expectation is false. Zixuan He [2] gave the exact earlier negative answer on 10 December 2026 (WRS-P006078, version 1), including counterexamples at radii one and three, with respective means 2 and 14 instead of 1 and 9. This predates the first version of this note. The original question was therefore already answered. Here we give a single formula at every odd positive radius. This infinite-family statement is not in He’s paper; we do not claim firstness for it or a new resolution of the original question.



**Theorem.** For every odd positive integer \(n\), there is a fixed permutation with mean exit time exactly \(n(n+1)\), whereas the identity gives \(n^2\).

**Proof.**

### A bounded potential computes the mean

Stop each trajectory when its actual state first belongs to the boundary. The original reflected and this absorbed trajectory agree up to the first hit, since their step rules differ only at the boundary. They therefore have the identical hitting time, including on trajectories that never hit.

We record why a first-step calculation below gives a genuine expectation. Suppose the stopped walk stays in a set \(I\) that contains its initial state, and suppose on \(I\) that \(h\) is nonnegative, bounded by \(H\), equals zero on the target, and satisfies
$$
 h(x)=1+\tfrac12\big(h(s(x,0))+h(s(x,1))\big)
$$
off the target, where \(s\) is the absorbed step function. The absorbed step leaves a target state fixed, so the expected decrease of \(h\) per step is \(1\) off the target and zero on it.

More precisely, let the independent fair bits have their usual product probability law, let \(X_t\) be the actual state after the first \(t\) bits, and put \(a_t=\Pr(\tau>t)\), \(b_t=\mathbb E h(X_t)\). For fixed \(t\), all \(2^t\) bit words have equal probability; summing the potential equation over these words and the next bit yields \(b_{t+1}=b_t-a_t\). Thus
$$
 \sum_{t=0}^{k-1}a_t+b_k=h(X_0).
$$
Since \(b_k\ge0\), the nonnegative series \(\sum_t a_t\) converges. In particular \(a_k\to0\), and \(0\le b_k\le H a_k\to0\) because \(h=0\) on the target. For every path the nonnegative integer-valued (possibly infinite) stopping time equals the sum of its survival indicators. Integrating this identity by monotone convergence gives
$$
 \mathbb E\tau=\sum_{t\ge0}a_t=h(X_0).
$$
This proves finiteness of the expectation without requiring an independent irreducibility or geometric-tail argument. The same calculation works from any state in \(I\).

For the identity permutation on the entire signed interval take \(h(x)=n^2-x^2\). It is nonnegative and vanishes on the target, and the mean of the values at \(x\pm1\) is \(h(x)-1\). Thus the identity mean from zero is \(n^2\).

### A parity-swapping permutation

To obtain a slower walk, we turn the central starting point into the reflecting end of a new path. For odd radius the even sites number exactly \(n\), and neither endpoint is even. By mapping odd proposals back into those sites except for one terminal transition, we can make them follow a path of length \(n\) with zero as a reflecting endpoint.

Write \(n=2r+1\) with \(r\ge0\). Define
$$
 \sigma(x)=\begin{cases}
 n,&x=n,\\
 x-1,&x \text{ even},\\
 -x-1,&x \text{ odd and }x<n.
 \end{cases}
$$
The parity-swapping permutation sends even inputs bijectively to odd inputs other than \(n\). The odd inputs other than \(n\) map bijectively to the even inputs; \(n\) is fixed. Equivalently, the inverse fixes \(n\), sends an even \(z\) to \(-z-1\), and sends any other odd \(z\) to \(z+1\). These formulas stay in the signed interval, so this is a genuine permutation of every state.

The stopped walk begun at zero stays in the set \(I\) of even sites and \(+n\). Indeed, from an even interior site \(x\) the left proposal produces \(-x\), and the right proposal produces \(-x-2\) unless \(x+1=n\), in which case it produces \(n\). Only \(+n\), not \(-n\), is in \(I\).

Relabel an even negative site \(-2j\) by \(2j-1\), and an even nonnegative site by itself; label \(+n\) by \(n\). The single formula for the label is \(f(x)=-x-1\) if \(x<0\), and \(f(x)=x\) otherwise. This labels \(I\) bijectively by \(0,1,\ldots,n\): the inverse label of an even integer is itself, that of an odd label \(j<n\) is \(-j-1\), and the inverse of \(n\) is \(n\). For \(x=0\) the two successor labels are \(0,1\), including when \(n=1\). At \(x=-2j\) the labels of its two successors are \(2j,2j-2\); at \(x=2j>0\) the successor labels are \(2j-1,2j+1\), with the latter equal to \(n\) at the rightmost even site. Thus the label follows the ordinary fair walk reflected with a holding step at zero, absorbed at \(n\).

Take the potential on \(I\)
$$
 h(x)=(n-f(x))(n+f(x)+1)=n(n+1)-f(x)(f(x)+1).
$$
It lies between zero and \(n(n+1)\), and is zero on the only target in \(I\). The displayed quadratic satisfies the desired first-step equation both at zero (its value at label 1 is two less) and at each label \(i\in\{1,\ldots,n-1\}\) (the two neighbors average to one less). Applying the bounded-potential calculation gives mean \(n(n+1)>n^2\) from zero. This includes \(n=1\) without a separate limit or exceptional argument. □

### The earlier seven-state witness and scope

For comparison, He [2], Theorem 1 and Table 1, pp. 2–3, uses the permutation
$$
(\sigma(-3),\ldots,\sigma(3))=(-1,-3,2,1,0,3,-2).
$$
The vector \((0,8,2,14,2,12,0)\), in this order of states, is a nonnegative bounded potential. In order \(-2,-1,0,1,2\), the successor pairs of values are \((2,12),(0,2),(12,14),(2,0),(14,8)\). The averages are respectively \(7,1,13,1,11\), exactly one less than the listed potential at each interior state. Applying the same lemma certifies these exact expectations from *every* state, in particular \(14>9\) from zero, greater than the value 12 of our odd-radius family at \(n=3\). This exact earlier witness is included for comparison, not priority.

He also notes the radius-one transposition of zero and one while fixing minus one (the reflection of our radius-one witness); this gives mean 2 rather than 1. In particular, the assertion about that transposition in [3], Remark 4.1, cannot be read as an equality statement for \(n=1\). Thus our formula at radius one is the reflection of He’s earlier witness, and at radius three gives a delay smaller than his. The force of the present result is the common formula for every positive odd radius. It does not address exact maximizing permutations or all even radii. He reports the exact maxima 2, 4 and 14 for radii 1, 2 and 3 by enumeration (Appendix A); no complete maximization formula is claimed here. It does not contradict the one-sided theorem in [3] or the typical-permutation linear-time result of Ganguly and Peres [1], Theorem 1.



## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/aac4bc13681f65f8213fd95eaace7b0bef178f3e/results/probability-and-statistics/pymar-sousi-permuted-walk-two-sided-exit/lean) verifies the full signed-integer permutation model and actual first endpoint hitting time of the reflected source walk, using an infinite product of independent fair bits. It proves the bounded-potential mean identity and almost-sure finiteness, the exact identity mean, and the explicit family at every positive odd radius, including one. The seven-state prior witness and its full mean vector are checked again for comparison, not as a new mathematical discovery. No external mathematical theorem parameters remain (grade A): all nine accepted modules were independently replayed and the 86 audited declarations use only standard Lean axioms or none. No finite enumeration or maximization claim is made for the formalization.

## AI Usage

OpenAI Dot developed the odd-radius construction, revised its proof using the bounded-potential argument, checked earlier literature and formalized the stated results. The finite witnesses at radii one and three are earlier results of Zixuan He.

## AI Reviewers

A separate OpenAI Dot review reconstructed the revised proof, checked the original question and earlier paper, tested the seven-state witness by exact arithmetic and independently replayed all nine accepted modules. This is AI review.

## Revision history

The revised proof preserves the explicit family and potentials, but uses the survival-series identity to justify actual means rather than relying on first-step uniqueness or an irreducibility argument. It explicitly credits He’s earlier solution and corrects the description of the parity-swapping permutation and the radius-one equality example.

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/pymar-sousi-permuted-walk-two-sided-exit/note.pdf) remains available.

## References

[1] Shirshendu Ganguly and Yuval Peres. Permuted Random Walk Exits Typically in Linear Time. In *Proceedings of the Eleventh Workshop on Analytic Algorithmics and Combinatorics (ANALCO)*, pp. 74–81, 2014.
[doi:10.1137/1.9781611973204.7](https://doi.org/10.1137/1.9781611973204.7)  [arXiv:1405.3290v1](https://arxiv.org/abs/1405.3290v1)

[2] Zixuan He. [A fixed permutation can delay two-endpoint exit beyond the identity](https://worldresearchstate.com/research/papers/WRS-P006078/v/1/). World Research State, WRS-P006078, version 1, 10 December 2026.

[3] Richard Pymar and Perla Sousi. A permuted random walk exits faster. *ALEA Latin American Journal of Probability and Mathematical Statistics*, 11(1):185–195, 2014.
[arXiv:1304.6704v1](https://arxiv.org/abs/1304.6704v1)
