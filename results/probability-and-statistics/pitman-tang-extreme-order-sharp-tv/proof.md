# Original question

Let $0=W_{0,n}\le W_{1,n}\le\cdots\le W_{n,n}$ be the ordered values of a walk through time $n$, shifted by its minimum. Pitman and Tang established convergence in total variation of the first $K$ terms to a vector $(W_1,\ldots,W_K)$ constructed from the two Feller chains (Pitman and Tang 2021, 2023). For symmetric continuous increments with an exponential moment, their published rate is $O_K(n^{-1/4})$. The 2021 preprint prints wider assumptions; we answer the question in the symmetric class specified by the 2023 journal statement and make no claim for general nonsymmetric laws.

> “We leave the question of whether the established rate is optimal as open problem.” *[Pitman and Tang, before Proposition 1.6 (2021)](https://arxiv.org/pdf/2007.13991v2#page=4); [published version, p. 100](https://www.columbia.edu/~wt2319/Extreme%20order.pdf#page=4).*



**Theorem 1**. *For symmetric nonatomic i.i.d. increments and $1\le K\le n$, the total-variation distance between $(W_{1,n},\ldots,W_{K,n})$ and its limit is at most $\min(1,CK/\sqrt n)$, with $C$ absolute. For symmetric Laplace increments it is at least $c/\sqrt n$ for each fixed $K$. The same statements hold for the successive gap vectors.*



The equality of the two vector total variations follows from the bijection given by successive differences and partial sums.

# Completion of the relevant segments

Use the coupling of (Pitman and Tang 2023, Lemma 2.1 and Theorem 1.1). The finite shifted order statistics in that coupling are the ordered union of $0$ and prefixes of two independent Feller chains, with the negative chain reflected. The lengths of the prefixes are the counts $N_n^+,N_n^-$ of positive and negative walk positions through time $n$. The corresponding union of the two full chains gives the limit statistics.

In each reflected chain, split the path at its successive future-minimum times, as in (Pitman and Tang 2023, Proposition 2.3). The terminal height of a segment is the least value among its noninitial states, and these terminal heights strictly increase in each chain. The initial state belongs instead to the preceding segment (or is zero). No nonzero locations tie: each selected finite sum of increments is nonatomic, and there are only countably many possible finite index sets; between the two independent chains use their nonatomic marginals.

Proposition 2.3 recovers the chronological walk by merging these segments in increasing order of terminal height. To see why the merged segments enter the correct finite prefixes, suppose the next segment is upward with terminal height $a$, and the previous reflected downward height is $b<a$ (or $b=0$ initially). Each noninitial state of the upward segment is at least $a$, so the corresponding walk position, after subtracting $b$, is positive. The reflected case gives negative positions.

The first $K$ merged terminal heights are $K$ distinct members of the limiting multiset. The terminal height of the $(K+1)$-st segment is strictly larger than all of these and hence larger than $W_K$. No later segment can contribute one of the first $K$ values. Thus those values are already revealed by the end of the first $K$ merged segments. Each such segment is among the first $K$ of its own sign. Writing $G_K^+,G_K^-$ for the respective cumulative lengths, it therefore suffices that $G_K^++G_K^-\le n$.

The segment durations have the marginal law of a ladder-index increment $L=\inf\{j>0:S_j>0\}$, by the two ladder identities in (Pitman and Tang 2023, Proposition 2.3) and symmetry. The Sparre Andersen formula gives $$q_\ell:=\mathbb P(L>\ell)=4^{-\ell}\binom{2\ell}{\ell}
    \le C_0(1+\ell)^{-1/2}.$$ It follows that $\mathbb E\min(L,n)\le C_1\sqrt n$. If $G_K^++G_K^->n$, the sum of its $2K$ durations each truncated at $n$ is at least $n$. Markov’s inequality therefore bounds the disagreement probability in the coupling by $2C_1K/\sqrt n$.

# A matching lower bound

Take the symmetric Laplace density $\tfrac12e^{-|x|}$. For $x>0$, let $a_j(x)=\mathbb P(S_1>x,\ldots,S_j>x)$ and set $a_0(x)=1$. The first positive step is exponential. Its memorylessness gives $a_j(x)=e^{-x}q_j$ for $j\ge1$: conditional on the first step exceeding $x$, its excess has the same law as the first step conditional on positivity.

If the unique overall minimum is at time $j$, the event $W_{1,n}>x$ means that both path pieces measured from time $j$ stay above $x$ at every noninitial step. For each fixed $j$ the backwards-negated left increments and the right increments are independent and have the same law, by symmetry. Summing the disjoint events and using $(\sum_{\ell\ge0}q_\ell z^\ell)^2=(1-z)^{-1}$ gives $$\mathbb P(W_{1,n}>x)=\sum_{j=0}^n a_j(x)a_{n-j}(x)
 =e^{-2x}+2e^{-x}(1-e^{-x})q_n\qquad (n\ge1).$$ At $x=\log 2$ it differs from its limit by $q_n/2\sim (2\sqrt{\pi n})^{-1}$. This lower bounds total variation for the first statistic and hence for any fixed $K$.

# Related Work

Pitman and Tang established the limit coupling and provided the exact segment reconstruction used here (Pitman and Tang 2021, 2023). Our bound uses the time by which the required segments are complete. Earlier work of Majumdar, Mounaix, and Schehr studied first-gap laws, including exponential tails (Majumdar, Mounaix, and Schehr 2014), and Pitman and Tang gave detailed Laplace-walk gap formulas (Pitman and Tang 2022). The explicit Laplace calculation above is used as a rate witness, not claimed as the first derivation of its finite marginal.

# AI Usage

OpenAI Dot used terminal heights to identify the first $K$ relevant segments, bounded their completion time, and derived the exact Laplace lower-bound witness.

# AI Reviewers

An independent OpenAI research agent checked the original scope, the finite-to-infinite coupling and completion-time bound, and the sharpness calculation.





Majumdar, Satya N., Philippe Mounaix, and Grégory Schehr. 2014. “On the Gap and Time Interval Between the First Two Maxima of Long Random Walks.” <https://arxiv.org/abs/1405.1222>.





Pitman, Jim, and Wenpin Tang. 2021. “Extreme Order Statistics of Random Walks.” <https://arxiv.org/abs/2007.13991v2>.





———. 2022. “Hidden Symmetries and Limit Laws in the Extreme Order Statistics of the Laplace Random Walk.” *Annals of Probability* 50 (4): 1647–73. <https://doi.org/10.1214/22-AOP1572>.





———. 2023. “Extreme Order Statistics of Random Walks.” *Annales de l’Institut Henri Poincaré, Probabilités Et Statistiques* 59 (1): 97–116. <https://doi.org/10.1214/22-AIHP1254>.




