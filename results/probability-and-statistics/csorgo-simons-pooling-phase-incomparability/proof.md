# Phase identifiability and tail incomparability of St Petersburg pooling limits (2006)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Abstract

The distribution of a St Petersburg pooling limit determines its circular phase measure uniquely. For two distinct phase measures, the positive and negative parts of the difference of the right tails have truncated integrals growing logarithmically with the same strictly positive coefficient. The signed truncated integral has nonconstant asymptotic dyadic oscillations. These conclusions establish both assertions conjectured by Csörgő and Simons in 2006.

## Original question and notation

Csörgő and Simons, [Pooling strategies for St Petersburg gamblers, Corollary 2 and the following conjecture, p. 985](https://projecteuclid.org/journals/bernoulli/volume-12/issue-6/Pooling-strategies-for-St-Petersburg-gamblers/10.3150/bj/1165269147.pdf#page=15), ask whether the law of the pooling limit $W_T$ uniquely determines the probability measure $T$ on the circular half-open interval $I=(1/2,1]$, and whether different measures yield incomparable random variables. Their [comparison-of-infinite-expectations convention, p. 976](https://projecteuclid.org/journals/bernoulli/volume-12/issue-6/Pooling-strategies-for-St-Petersburg-gamblers/10.3150/bj/1165269147.pdf#page=6) considers positive and negative parts of a tail difference separately.

The source gives the characteristic exponent


$$
ib_Tt+\int_{(0,\infty)}(e^{itx}-1-itx/(1+x^2))\,\nu_T(dx),
$$


with a finite drift $b_T$ and positive Lévy measure whose strict right tail is


$$
H_T(x)=\nu_T((x,\infty))
 =\int_I\gamma\,2^{-\lfloor\log_2(\gamma x)\rfloor}\,T(d\gamma),
 \qquad 1/x\le H_T(x)\le2/x. \tag{1}
$$


Write $p_T(x)=\Pr(W_T>x)$.

## Phase recovery

The measure has representation


$$
\nu_T(A)=\int_I\sum_{m\in\mathbb Z}\gamma2^{-m}
      \mathbf1_{\{2^m/\gamma\in A\}}\,T(d\gamma).
$$


Indeed its tail follows by summing the geometric series over $m>\log_2(\gamma x)$. On $[1,2)$ only $m=0$ contributes. Thus for every Borel $B\subset I$,


$$
T(B)=\int_{[1,2)}x\,\mathbf1_{\{1/x\in B\}}\nu_T(dx). \tag{2}
$$


This is valid at the half-open endpoints and for arbitrary Borel phase measures, including atoms. The law of $W_T$ determines $\nu_T$ by Lévy–Khintchine uniqueness and hence determines $T$.

## Integrated tail comparison

We claim


$$
\int_1^\infty|p_T(x)-H_T(x)|\,dx<\infty. \tag{3}
$$


By the Lévy–Itô decomposition at jump size 1, write $W_T=Z+S$, where $S=\sum_{i=1}^N J_i$ is compound Poisson, $N$ has mean $\lambda=H_T(1)$, and the independent jumps have distribution $\nu_T|_{(1,\infty)}/\lambda$. The independent variable $Z$ is the adjusted drift and compensated jumps at most 1; its variance is bounded by $\int_0^1 2xH_T(x)dx\le4$. The drift adjustment is absolutely convergent: the small-jump integrand $x-x/(1+x^2)$ is bounded by $x^2$ for $0<x\le1$, and the large-jump compensator by 1. Thus $\mathbb E|Z|<\infty$.

Let $M=\max_{1\le i\le N}J_i$, with zero for empty maximum. Every nonlargest summand pairs with one largest, so $S-M\le\sum_{i<j}\min(J_i,J_j)$. Put $q(x)=H_T(\max(x,1))$. By independent jump tails and the Poisson factorial moment,


$$
\mathbb E(S-M)\le \tfrac12\int_0^\infty q(x)^2dx
 \le\tfrac12(\lambda^2+4)<\infty.
$$


Consequently $\mathbb E|W_T-M|<\infty$. The integral over $[1,\infty)$ of the absolute difference of two threshold indicators is bounded by the absolute difference of their thresholds. Tonelli gives


$$
\int_1^\infty|p_T(x)-\Pr(M>x)|dx\le\mathbb E|W_T-M|.
$$


Also $\Pr(M>x)=1-e^{-H_T(x)}$ for $x\ge1$; the difference from $H_T(x)$ is between 0 and $H_T(x)^2/2\le2x^{-2}$. This proves (3). This is an integrated comparison, not a pointwise tail approximation at phase atoms.

## Dyadic cancellation and incomparability

Equation (1) gives $H_T(2^kx)=2^{-k}H_T(x)$ for integer k. For a single phase $\gamma$, on $[1,2)$ the tail equals $2\gamma$ until $1/\gamma$, then $\gamma$. Its band integral is $2\gamma(1/\gamma-1)+\gamma(2-1/\gamma)=1$, including $\gamma=1$. Integration over the mixture shows $\int_1^2 H_T=1$.

For distinct $T_1,T_2$, write $h=H_{T_1}-H_{T_2}$, $d=p_{T_1}-p_{T_2}$. The integral of h on $[1,2]$ vanishes. If h were zero almost everywhere there, right continuity and scaling would make it identically zero, contradicting (2). Therefore


$$
A=\int_1^2h_+(x)\,dx=\int_1^2h_-(x)\,dx
 =\tfrac12\int_1^2|h(x)|dx>0,
$$


with $u_+=\max(u,0)$, $u_-=\max(-u,0)$. By dyadic scaling, each sign contributes area A on every complete band; the partial final band is bounded by A. Hence $\int_1^B h_\pm=A\log_2B+O(1)$. Equation (3) implies $d-h$ is integrable, and both sign-part functions are 1-Lipschitz. Therefore


$$
\int_0^B d_\pm(x)\,dx=A\log_2 B+O(1).
$$


Both signs diverge, which proves incomparability and precludes even eventual stochastic dominance. Negative tails are integrable because $S\ge0$ and $\mathbb E|Z|<\infty$.

For the signed integral, define the finite constant


$$
C=\int_0^1d(x)dx+\int_1^\infty(d(x)-h(x))dx.
$$


Each complete dyadic band of h contributes zero, so


$$
\int_0^B d(x)dx=C+\int_1^{B/2^{\lfloor\log_2 B\rfloor}}h(u)\,du+o(1).
$$


The primitive on $[1,2]$ is continuous and nonconstant, with zero at both endpoints, since h is not zero almost everywhere. Along $B=2^m$ and $B=2^m r$ for a suitable $1<r<2$, the signed integral has different subsequential limits and hence no improper integral.

Finally the right tail alone determines the phase law:


$$
\int_1^2|2^mp_T(2^mx)-H_T(x)|dx
 =\int_{2^m}^{2^{m+1}}|p_T(u)-H_T(u)|du\to0.
$$


Right continuity and scaling recover the complete Lévy tail and (2) recovers T.

## Earlier results

The original source's Lemmas 1–3, pp. 986–987, establish the finite-sum pair-minimum comparison, Lemma 4, pp. 987–988, gives dyadic integration, and Eqs. (39)–(40) establish finite-pooling oscillation. The current proof extends these ideas to the compensated compound Poisson representation and general phase measures. Csörgő (2010), pp. 295–296, proves uniqueness of a single phase; Watanabe–Yamamuro (2012) and Berkes–Györfi–Kevei (2015) give related pointwise semistable estimates. The source's mixed law, realization of all phases and finite-pooling results are already known.

## AI Usage

OpenAI Dot developed the phase inversion, integrated comparison and dyadic analysis.

## AI Reviewers

A separate OpenAI Dot agent independently reviewed the original statement, the full proof and priority.

## References

- S. Csörgő and G. Simons, [Pooling strategies for St Petersburg gamblers](https://doi.org/10.3150/bj/1165269147), Bernoulli 12(6), 971–1002 (2006).
- K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge University Press (1999).
- S. Csörgő, [Probabilistic approach to limit theorems for the St Petersburg Game](https://acta.hu/download.phtml?id=3101), Acta Sci. Math. (Szeged) 76, 233–350 (2010).
- T. Watanabe and K. Yamamuro, [Tail behaviors of semi-stable distributions](https://doi.org/10.1016/j.jmaa.2012.03.053), J. Math. Anal. Appl. 393(1), 108–121 (2012).
- I. Berkes, L. Györfi and P. Kevei, [Tail probabilities of St. Petersburg sums, trimmed sums, and their limit](https://arxiv.org/abs/1507.02846v1) (2015).
- S. Csörgő and P. Kevei, [Merging asymptotic expansions for cooperative gamblers in generalized St. Petersburg games](https://doi.org/10.1007/s10474-008-7193-8), Acta Math. Hungar. 121, 119–156 (2008).
- P. Kevei and S. Csörgő, [Merging of linear combinations to semistable laws](https://doi.org/10.1007/s10959-007-0138-2), J. Theor. Probab. 22, 772–790 (2009).
