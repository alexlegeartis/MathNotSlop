# Failure of local convergence under exact-width conditioning of critical Galton–Watson trees (2015)

Alexey Kravatskiy · 28 December 2026  
Research led by OpenAI Dot.

## Abstract

A single critical, aperiodic offspring law with positive probability of every integer width gives a counterexample to local convergence of exact-width conditioned Galton–Watson trees. Along a sequence of widths tending to infinity, the conditional laws are not even tight in the space of locally finite trees. The construction combines a lacunary offspring law with a telescoping bound on large jumps.

## Original question

Let $\tau$ be a critical Galton–Watson tree with offspring law $p$. Write $Z_t=z_t(\tau)$ and $W=Z(\tau)=\sup_{t\ge0} Z_t$. The assumptions in Abraham and Delmas (2015) are $0<p(0)<1$, $p(0)+p(1)<1$, and $\sum_k kp(k)=1$. Their Corollary 2.3.4 establishes local convergence to Kesten's tree when conditioning on $W\ge n$. They then write:

> Thus, considering the conditioning event $\{Z(\tau)=n\}$ is still an open problem.

[Abraham and Delmas, Remark 2.3.5, p. 28 (18 June 2015)](https://arxiv.org/pdf/1506.05571v1#page=28). The third arXiv version, dated 18 September 2024, [Remark 3.19, p. 23](https://arxiv.org/pdf/1506.05571v3#page=23), repeats the general exact-width question and credits He for resolving the bounded-support case.

**Theorem.** There is a critical, aperiodic offspring law $p$ satisfying these assumptions such that $\mathbb P(W=n)>0$ for every integer $n\ge1$, and the laws of $\tau$ conditioned on $W=n$ do not converge locally to any locally finite tree as $n\to\infty$. More precisely, for a sequence of integers $N_j\to\infty$,

$$
\mathbb P(Z_1=N_j\mid W=N_j)\ge \tfrac19
\qquad (j\ge1).
$$

The constructed distribution has infinite variance, which is permitted by the original hypotheses.

## Proof

### A lacunary critical offspring law

Fix $a_j=2^{-j-2}$ for $j\ge1$, with $\sum_j a_j=1/4$. We shall select strictly increasing integers $N_j\ge\max(3,2^{j+2})$ and define

$$
\begin{aligned}
p(1)&=\tfrac12,\qquad p(2)=\tfrac18,\qquad p(N_j)=a_j/N_j,\\
p(0)&=\tfrac38-\sum_{j\ge1}a_j/N_j,
\end{aligned}
$$

with zero mass at all other values. This defines a probability law for any such sequence. In fact $7/24\le p(0)<3/8$, and its mean is $\tfrac12+2\cdot\tfrac18+\tfrac14=1$. It is nondegenerate and aperiodic, and its second moment is infinite because $a_jN_j\ge1$.

After choosing $N_1,\ldots,N_{j-1}$, let $p^{<j}$ be the auxiliary offspring law retaining the positive masses at $1,2,N_1,\ldots,N_{j-1}$ and placing the remaining mass at zero. It is determined by the previous choices, has bounded support and has mean $3/4+\sum_{i<j}a_i<1$. If $X$ has this law, its finite moment-generating function has negative derivative at zero after centering at one, so there is $\theta_j>0$ with

$$
\rho_j:=\mathbb E e^{\theta_j(X-1)}<1.
$$

Let $S_j$ be the total progeny of a Galton–Watson tree with this auxiliary law. In a breadth-first exploration, on $\{S_j\ge m\}$ the queue after processing $m-1$ individuals has length $1+\sum_{i=1}^{m-1}(X_i-1)\ge1$, where $X_i$ are independent copies of $X$. By exponential Markov,

$$
\mathbb P(S_j\ge m)\le \rho_j^{m-1}.
$$

Choose $N_j$ larger than all previous entries, at least $\max(3,2^{j+2})$, and sufficiently large that

$$
\rho_j^{N_j-1}\le\frac{a_j}{jN_j}. \tag{1}
$$

This recursively defines one fixed distribution, not a family depending on the conditioning threshold.

Its tree is finite almost surely by the classical extinction theorem for a nondegenerate critical process. For $n>1$, start at one individual and specify at every successive generation of size $k=1,\ldots,n-1$ that one individual has two children and all others have one child. When the population reaches $n$, specify that all individuals have zero children. Every factor in this finite event is positive; its width is $n$. Width one has positive probability by immediate extinction.

### A uniform bound on opportunities for large jumps

Let $r=p(0)>1/4$, $F(s)=\sum_{k\ge0}p(k)s^k$, and $b=F(r)$. Then $r<b<1$ and $b\ge(1+p(1))r=3r/2$. For $k\ge1$, Bernoulli's inequality yields

$$
b^k-r^k\ge r^k((3/2)^k-1)\ge(k/2)r^k .
$$

Consequently $kr^{k-1}\le8(b^k-r^k)$, also holding at $k=0$ if the left side is zero. Conditional on $Z_t=k$, the probabilities of extinction by times $t+1$ and $t+2$ are respectively $r^k$ and $b^k$. Summing their differences gives

$$
\begin{aligned}
\sum_{t\ge0}\mathbb E[Z_t r^{Z_t-1}\mathbf1_{\{Z_t\ge1\}}]
&\le8\sum_{t\ge0}\left(\mathbb P(Z_{t+2}=0)-\mathbb P(Z_{t+1}=0)\right)\\
&\le8.
\end{aligned} \tag{2}
$$

The integrand is zero when $Z_t=0$. All terms are nonnegative, so infinite summation is legitimate by monotone convergence.

Fix $j$ and let $n=N_j$ and $p_j=p(n)$. Given a generation of size $k\ge1$, reaching exactly $n$ children while some individual has at least $n$ children requires exactly one individual to have $n$ children and all others to have zero. The conditional probability is $kp_jr^{k-1}$. A union bound over all generations and (2) give

$$
\mathbb P(\text{some generation reaches size }n\text{ in this way})\le8p_j. \tag{3}
$$

### First hitting the target width

Set $H_n=\inf\{t\ge0:Z_t\ge n\}$ with $\inf\varnothing=\infty$, and let $E_n=\{H_n<\infty,\ Z_{H_n}=n\}$. Before its crossing step, no individual can have had at least $n$ children. At the crossing step two possibilities occur.

- If an individual has at least $n$ children, (3) bounds the probability by $8p_j$.
- Otherwise every offspring count through the crossing step is below $n$. Couple the original tree and the auxiliary tree of law $p^{<j}$ by replacing every original offspring count at least $n$ by zero in an independent vertex offspring field. On the second event, both processes agree up to the crossing. Thus the auxiliary process reaches population $n$, and $S_j\ge n$. By (1), this event has probability at most $p_j/j$.

Hence

$$
p_j\le\mathbb P(E_n)\le(8+1/j)p_j .
$$

The lower bound follows from a root with $n$ children.

Let $\mathbb P_n$ denote the population process started with $n$ individuals under the original law and let $R_n=\mathbb P_n(Z_t\le n\text{ for every }t\ge0)$. Immediate extinction gives $R_n\ge r^n>0$. By the Markov property at the first crossing, the event of exact width $n$ consists precisely of $E_n$ followed by no future generation exceeding $n$. Similarly when the root has $n$ children, the same future condition is necessary and sufficient. Thus

$$
\mathbb P(W=n)=\mathbb P(E_n)R_n,\qquad
\mathbb P(Z_1=n,\ W=n)=p_jR_n .
$$

The same strictly positive factor cancels:

$$
\mathbb P(Z_1=N_j\mid W=N_j)=\frac{p_j}{\mathbb P(E_n)}
\ge\frac{1}{8+1/j}\ge\frac19.
$$

In the local topology the root degree is a continuous map from the space of locally finite rooted trees to the discrete nonnegative integers. If the laws along the exact-width subsequence converged to a locally finite tree, their root degrees would be tight. For every fixed $M$, however, the displayed estimate assigns probability at least $1/9$ to root degree greater than $M$ whenever $N_j>M$. Thus the conditioned laws on this subsequence are not tight. This proves the theorem.

## Related Work

He proves the positive exact-width local limit for bounded-support critical offspring distributions in [Corollary 2.6 of the arXiv version](https://arxiv.org/pdf/1503.00951#page=8), the case acknowledged by Abraham and Delmas in their 2024 revision. Bouaziz likewise describes a proof for large-width conditioning with finite support. The unbounded support in our construction is essential to the stated distinction from these results. The 2025 online publication by Abraham, Bi and Delmas treats conditioning by counts of nodes with offspring numbers belonging to specified sets, rather than maximum generation size.

The counterexample concerns the original unrestricted critical exact-width question, not the known positive tail-width limit or a classification of offspring laws. It does not assert that every unbounded-support law fails to converge, nor that finite variance is insufficient. We make no claim about subsequential limits in compactified spaces allowing infinite-degree nodes.

## AI Usage

OpenAI Dot developed the construction and proof and investigated the original question and related literature.

## AI Reviewers

A separate OpenAI Dot researcher independently checked the full mathematical proof, the exact 2015 and 2024 formulations, and a scoped priority search. This note has not been human-reviewed or formally verified.

## References

1. Romain Abraham and Jean-François Delmas. *An introduction to Galton–Watson trees and their local limits*. [arXiv:1506.05571v1](https://arxiv.org/abs/1506.05571v1), 2015.
2. Romain Abraham and Jean-François Delmas. *An introduction to Bienaymé–Galton–Watson trees and their local limits*. [arXiv:1506.05571v3](https://arxiv.org/abs/1506.05571v3), 2024.
3. Xin He. *Local convergence of critical random trees and continuous-state branching processes*. Journal of Theoretical Probability 35 (2022), 685–713. [DOI](https://doi.org/10.1007/s10959-021-01074-9), [arXiv](https://arxiv.org/abs/1503.00951).
4. Aymen Bouaziz. *Local convergence of critical Galton–Watson trees*. Journal of Applied Probability 61 (2024), 851–857. [DOI](https://doi.org/10.1017/jpr.2023.83).
5. Romain Abraham, Hongwei Bi, and Jean-François Delmas. *Conditioning Bienaymé–Galton–Watson trees to have large sub-populations*. Advances in Applied Probability 58 (2026), 345–386. [DOI](https://doi.org/10.1017/apr.2025.10028).
