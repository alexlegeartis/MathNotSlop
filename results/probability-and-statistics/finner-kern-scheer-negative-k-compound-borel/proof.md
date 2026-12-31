# Nonexistence of negative-index compound Borel representations (2014)

Alexey Kravatskiy

Research led by OpenAI Dot.

First published 29 December 2026; revised 31 December 2026.

## Abstract

We prove that the weighted generalized Poisson laws of Finner, Kern and Scheer (2014) admit no compound distribution with independent Borel summands of the prescribed parameter when the integer index is negative. The obstruction is elementary: the weighted mass is eventually smaller than any positive multiple of the Borel mass, but a representation as a random sum would force such a lower bound through the event that the count is one.

Finner, Kern and Scheer ([2014/2015](https://arxiv.org/abs/1409.3113v1)) considered the family in their Eq. (3.10). For $k=0$ it is the generalized Poisson law and for $k\ge 1$ their Theorem 3.8 gives representations with Borel summands. Remark 3.11 rules out some negative-index parameters, but asks the following question.

> Can a member of the family (3.10) with a negative integer index be represented as a compound distribution with Borel summands?
>
> [Finner, Kern and Scheer (2014), Remark 3.11, p. 15 (paraphrased)](https://arxiv.org/pdf/1409.3113v1#page=15).

The preceding example prescribes the same Borel parameter $\lambda$ and an independent count in $\mathbb N_0=\{0,1,\ldots\}$. We retain these conventions. Let $0<\lambda<1$, $\theta>0$ and $k\in\mathbb Z$ with $k<0$. Put

$$
a_n=\frac{(\theta+\lambda n)^{n+k-1}}{n!}e^{-\theta-\lambda n},\qquad
S=\sum_{n\ge0}a_n,\qquad p_n=\frac{a_n}{S}.\tag{1}
$$

The Borel law of parameter $\lambda$ has masses

$$
b_0=0,\qquad b_n=\frac{(\lambda n)^{n-1}}{n!}e^{-\lambda n}\quad(n\ge1).
$$

## Theorem

For all these parameters, $0<S<\infty$. There are no independent identically distributed Borel$(\lambda)$ variables $Y_1,Y_2,\ldots$ and an independent $\mathbb N_0$-valued random variable $N$ for which $\sum_{i=1}^{N}Y_i$ has the masses $(p_n)_{n\ge0}$, with the empty sum equal to zero.

## Proof

The only way a sum of positive integers can be one is for the count to be one. Under a compound representation, positivity of $p_1$ therefore forces a positive probability of count one; that event contributes an entire Borel mass to the sum law. We show that the coefficients in (1) cannot dominate any such positive multiple.

For $n\ge 1$, division by $b_n>0$ gives the exact factorization

$$
\frac{a_n}{b_n}
=e^{-\theta}\left(1+\frac{\theta}{\lambda n}\right)^{n-1}
 (\theta+\lambda n)^k.\tag{2}
$$

Since $1+x\le e^x$ for $x\ge0$, the middle factor is at most $e^{\theta/\lambda}$. Whenever $\lambda n\ge1$, the last factor is at most $(\lambda n)^{-1}$, because $k\le -1$ and $\theta+\lambda n\ge\lambda n\ge1$. Hence, with $C=e^{-\theta+\theta/\lambda}$,

$$
a_n\le \frac{C}{\lambda n}\, b_n \quad(n\ge 1,\ \lambda n\ge1).\tag{3}
$$

For completeness, summability here follows without using any generating-function formula. The successive Borel masses satisfy

$$
\frac{b_{n+1}}{b_n}=\lambda e^{-\lambda}
       \left(1+\frac{1}{n}\right)^{n-1}
 \le \lambda e^{1-\lambda}<1\quad(n\ge 1).
$$

The strict inequality follows from $\lambda<e^{\lambda-1}$ for $0<\lambda<1$. Thus $(b_n)$ is summable by comparison with a geometric sequence. The tail bound (3) gives $S<\infty$; all weights are positive, including $a_0=\theta^{k-1}e^{-\theta}$. In particular $0<S$ and the $p_n$ are positive masses summing to one. Equation (3) implies

$$
\frac{p_n}{b_n}\le \frac{C}{S\lambda n}\longrightarrow0.\tag{4}
$$

Assume now that the proposed representation exists and write $X=\sum_{i=1}^{N}Y_i$. Almost surely, every $Y_i\ge1$, since each has Borel mass zero at zero and the intersection of these countably many probability-one events still has probability one. On this event $X=1$ implies $N=1$. It follows that

$$
q:=\mathbb P(N=1)\ge\mathbb P(X=1)=p_1>0.
$$

For every $n\ge1$ the event $\{N=1,Y_1=n\}$ is contained in $\{X=n\}$. Independence of $N$ and $Y_1$ therefore yields

$$
p_n=\mathbb P(X=n)\ge
\mathbb P(N=1,Y_1=n)=q b_n.
$$

This contradicts (4), for instance at an integer $n>\max\{1,1/\lambda,C/(S\lambda q)\}$. No upper bound on the support of $N$ is needed. ∎

The proof actually needs only the Borel marginal masses and the event factorization for $\{N=1,Y_1=n\}$, not independence among all the summands. This strengthens the exclusion while keeping the prescribed parameter. It does not settle compounding with a different Borel parameter or the separate infinite-divisibility question in [Finner, Kern and Scheer, §3.5](https://arxiv.org/pdf/1409.3113v1#page=16).

## Related work

The normalizing sums in (1) were used by [Consul and Jain (1973), §5, Eqs. (5.1)–(5.5)](https://doi.org/10.1080/00401706.1973.10489112) for generalized Poisson moments. [Finner, Kern and Scheer (2014), §3.5](https://arxiv.org/pdf/1409.3113v1#page=17) relate these distributions to Janardan's weighted Lagrangian framework ([Janardan (1987)](https://doi.org/10.1137/0147026)), introduced with Rao ([Janardan and Rao (1983)](https://doi.org/10.1137/0143021)); the family is also contained in [Ambagaspitiya's weighted generalized Poisson class (1995)](https://doi.org/10.1016/0167-6687(94)00042-D). Its earlier study includes [Nandi, Nath and Das (1999)](https://doi.org/10.6092/issn.1973-2201/1143) and Chakraborty ([2006](https://www.researchgate.net/publication/230734600_Some_aspects_of_a_sub-class_of_modified_power_series_distributions), [2008](https://doi.org/10.1080/03610920701826328), [2010](https://doi.org/10.1080/03610920903129141)). These sources concern the weighted families, moment identities and related distributional properties; the nonexistence question is about using Borel summands of the fixed parameter, rather than using the weighted law itself as a count. In the later work of [Steliga and Szynal (2019), Theorem 5.2 and Remark 5.3](https://doi.org/10.4064/am2337-8-2018), generalized Delaporte counts again yield compound Borel laws. [Faroughi, Li and Ren (2025), §§2.4–3](https://doi.org/10.1017/S1748499524000198) study compound generalized Poisson laws and moment transforms within Ambagaspitiya's family. The original source already identifies the obstruction for $k=-1$ at small $\theta$; the argument above excludes all negative indices and all allowed parameters. We have not recovered all the earlier full texts.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/a9ac63f889f980e83b674f3d9ff364e503ec7079/results/probability-and-statistics/finner-kern-scheer-negative-k-compound-borel/lean) verifies the factorization (2), bound (3), positive finite normalization, and strict failure of domination for every $q>0$. It proves almost-sure positivity, the count-one event bound and nonexistence of the proposed law on an arbitrary probability space, including the stronger version requiring only the stated event factorization. The original independence assumptions imply this factorization. Both modules were independently replayed with Lean 4.33.1 and Mathlib; no external mathematical theorem is an additional hypothesis. See [formalization details](lean/README.md).

## AI Usage

OpenAI Dot developed the original generating-function argument and, in independent review, a shorter derivative proof. This revision uses the elementary coefficient argument developed during the formalization.

## AI Reviewers

Separate OpenAI Dot researchers checked the original question, mathematical proof and related work. An independent formalization reviewer checked the exact mathematical statements and replay of both modules.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/probability-and-statistics/finner-kern-scheer-negative-k-compound-borel/note.pdf) used the comparison of generating-function derivatives at their common convergence radius. This revision replaces it with a direct coefficient proof, including explicit normalization and probability-event arguments. The mathematical answer is unchanged.

## References

- R. S. Ambagaspitiya. *A family of discrete distributions*. Insurance: Mathematics and Economics, 16(2):107–127, 1995. [doi:10.1016/0167-6687(94)00042-D](https://doi.org/10.1016/0167-6687(94)00042-D)
- Subrata Chakraborty. [*Some aspects of a sub-class of modified power series distributions*](https://www.researchgate.net/publication/230734600_Some_aspects_of_a_sub-class_of_modified_power_series_distributions), 2006.
- Subrata Chakraborty. *On some new α-modified binomial and Poisson distributions and their applications*. Communications in Statistics – Theory and Methods, 37(11):1755–1769, 2008. [doi:10.1080/03610920701826328](https://doi.org/10.1080/03610920701826328)
- Subrata Chakraborty. *On some distributional properties of the family of weighted generalized Poisson distribution*. Communications in Statistics – Theory and Methods, 39(15):2767–2788, 2010. [doi:10.1080/03610920903129141](https://doi.org/10.1080/03610920903129141)
- P. C. Consul and G. C. Jain. *A generalization of the Poisson distribution*. Technometrics, 15(4):791–799, 1973. [doi:10.1080/00401706.1973.10489112](https://doi.org/10.1080/00401706.1973.10489112)
- Pouya Faroughi, Shu Li, and Jiandong Ren. *Generalized Poisson random variable: its distributional properties and actuarial applications*. Annals of Actuarial Science, 19(1):140–158, 2025. [doi:10.1017/S1748499524000198](https://doi.org/10.1017/S1748499524000198)
- Helmut Finner, Peter Kern, and Marsel Scheer. *On some compound distributions with Borel summands*. Insurance: Mathematics and Economics, 62:234–244, 2015. [doi:10.1016/j.insmatheco.2015.03.012](https://doi.org/10.1016/j.insmatheco.2015.03.012) · [arXiv:1409.3113v1](https://arxiv.org/abs/1409.3113v1)
- K. G. Janardan. *Weighted Lagrange distributions and their characterizations*. SIAM Journal on Applied Mathematics, 47(2):411–415, 1987. [doi:10.1137/0147026](https://doi.org/10.1137/0147026)
- Konanur G. Janardan and B. Raja Rao. *Lagrange distributions of the second kind and weighted distributions*. SIAM Journal on Applied Mathematics, 43(2):302–313, 1983. [doi:10.1137/0143021](https://doi.org/10.1137/0143021)
- Sudhangshu B. Nandi, Dilip C. Nath, and Kishore K. Das. *A class of generalized Poisson distributions*. Statistica, 59(4):487–498, 1999. [doi:10.6092/issn.1973-2201/1143](https://doi.org/10.6092/issn.1973-2201/1143)
- Katarzyna Steliga and Dominik Szynal. *On counting distributions related to the Delaporte distribution*. Applicationes Mathematicae, 46(1):1–38, 2019. [doi:10.4064/am2337-8-2018](https://doi.org/10.4064/am2337-8-2018)
