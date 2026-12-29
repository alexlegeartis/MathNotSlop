# Borel measurability of the multivariate maximum domain of attraction (2022)

Alexey Kravatskiy  
Research led by OpenAI Dot

## Abstract

In every finite dimension, the set of laws admitting a coordinatewise affine limit of their sample maxima with all marginals nondegenerate is Borel in the weak topology. More precisely, it belongs to the Borel class $\Delta^0_4$. Two continuous trimmed quantile averages select canonical normalizations, after which convergence is characterized by countably many closed-set tests. This answers the Borel-measurability question of Leonetti and Khorrami Chokami (2022); no optimality of the Borel rank is asserted.

## Original question

Fix an integer $k\geq1$. Let $\mathcal P=\mathcal P(\mathbb R^k)$ denote the space of Borel probability laws with the weak topology. For $\mu\in\mathcal P$, write $M_n(\mu)$ for the law of the coordinatewise maximum of $n$ independent random vectors with common law $\mu$. If $u$ is a map, $u_\#\mu$ denotes the image law of $\mu$ under $u$.

In Definition 1.1 of Leonetti and Khorrami Chokami (2022), the maximum domain of attraction $\mathcal D$ consists of all $\mu$ for which there are coordinatewise affine maps

$$u_n(x)_i=a_{n,i}x_i+b_{n,i},\qquad a_{n,i}>0,\quad 1\le i\le k,$$

such that $(u_n)_\# M_n(\mu)$ converges weakly to a law $G$ with each marginal nondegenerate (not concentrated at a point). The authors establish density and meagerness, and ask the reader to

> establish the topological complexity of $\mathcal D$ and, in particular, whether it is a Borel set.

[Leonetti–Khorrami Chokami (2022), original preprint §4, p. 7](https://arxiv.org/pdf/2203.15761v1#page=7); [revised version §4, p. 7](https://arxiv.org/pdf/2203.15761v2#page=7).

**Theorem.** For every $k\geq1$, the set $\mathcal D\subset\mathcal P(\mathbb R^k)$ belongs to the Borel class $\Delta^0_4$ of the weak topology, and hence is Borel.

This answers the explicit Borel question, without determining the least possible Borel class or the separate measure-theoretic question.

## Continuous normalization

For a law $\nu$ on $\mathbb R$, let

$$F_\nu(x)=\nu((-\infty,x]),\qquad Q_\nu(t)=\inf\{x:F_\nu(x)\geq t\},\quad 0<t<1.$$

The quantile $Q_\nu$ is finite and nondecreasing. Define

$$L(\nu)=8\int_{1/8}^{1/4}Q_\nu(t)\,dt,\qquad
U(\nu)=8\int_{3/4}^{7/8}Q_\nu(t)\,dt,$$

and $s(\nu)=U(\nu)-L(\nu)\geq0$. Both integrals are finite because the intervals are bounded away from 0 and 1. For $f(x)=ax+b$ with $a>0$, the identity $Q_{f_\#\nu}(t)=aQ_\nu(t)+b$ gives

$$L(f_\#\nu)=aL(\nu)+b,\qquad s(f_\#\nu)=a s(\nu). \tag{1}$$

Trimmed quantile averages, unlike individual quantiles, are continuous for weak convergence, even at laws with atoms. Suppose $\nu_j\Rightarrow\nu$. At each continuity point $t$ of the nondecreasing $Q_\nu$, one has $Q_{\nu_j}(t)\to Q_\nu(t)$. To see this, fix $\varepsilon>0$ and choose continuity points $x_-<Q_\nu(t)<x_+$ of $F_\nu$ within $\varepsilon$ of $Q_\nu(t)$ with $F_\nu(x_-)<t<F_\nu(x_+)$. The left strict inequality follows from the definition of the infimum. Failure of the right strict inequality throughout a right neighborhood of $Q_\nu(t)$ would give a right jump of $Q_\nu$ at $t$, contrary to continuity. Weak convergence gives the corresponding strict inequalities for $F_{\nu_j}$ eventually, squeezing $Q_{\nu_j}(t)$.

There are at most countably many discontinuities of $Q_\nu$. Choose finite continuity points $A<B$ of $F_\nu$ with $F_\nu(A)<1/8$ and $F_\nu(B)>7/8$. The same bounds hold for $F_{\nu_j}$ eventually. Hence

$$A\leq Q_{\nu_j}(t)\leq B,\qquad 1/8\leq t\leq7/8,$$

for all sufficiently large $j$. Dominated convergence proves continuity of $L$, $U$ and $s$ without any moment or atomlessness assumption.

Every nondegenerate univariate extreme-value law has a strictly increasing quantile on $(0,1)$, by the classical Fisher–Tippett–Gnedenko classification ([de Haan–Ferreira, Theorem 1.1.3](https://doi.org/10.1007/0-387-34471-3), also [Leonetti–Khorrami Chokami, Theorem 2.2](https://arxiv.org/pdf/2203.15761v2#page=3)). Thus $s(\nu)>0$ for such a law. For arbitrary laws, we only need the implication that $s(\nu)>0$ rules out a point mass.

For $\lambda\in\mathcal P$, let $\lambda_i$ be its $i$th marginal and set $L_i(\lambda)=L(\lambda_i)$ and $s_i(\lambda)=s(\lambda_i)$. Marginalization preserves weak convergence, so these functions are continuous. Let

$$O=\{\lambda\in\mathcal P:s_i(\lambda)>0\text{ for every }i\}.$$

This is open. On $O$, define

$$A_\lambda(x)_i=\frac{x_i-L_i(\lambda)}{s_i(\lambda)},\qquad N(\lambda)=(A_\lambda)_\#\lambda.$$

The map $N:O\to\mathcal P$ is continuous. If $\lambda_j\Rightarrow\lambda\in O$, the coefficients of $A_{\lambda_j}$ converge to those of $A_\lambda$, with positive limiting denominators. For any bounded continuous test function $h$, $h\circ A_{\lambda_j}$ converges uniformly to $h\circ A_\lambda$ on each compact subset. Tightness and weak convergence imply that the integrals of these functions against $\lambda_j$ converge to the integral of $h\circ A_\lambda$ against $\lambda$.

By (1), $N$ is invariant under every positive coordinatewise affine transformation. Also $L_i(N(\lambda))=0$ and $s_i(N(\lambda))=1$ for every coordinate.

## A convergence criterion

The map $\mu\mapsto M_n(\mu)$ is continuous: the product law $\mu^{\otimes n}$ depends continuously on $\mu$ for each fixed $n$, and the coordinatewise maximum is a continuous map from $(\mathbb R^k)^n$ to $\mathbb R^k$. Define

$$O_n=\{\mu:M_n(\mu)\in O\},\qquad T_n(\mu)=N(M_n(\mu))\quad(\mu\in O_n).$$

Each $O_n$ is open, and $T_n$ is continuous on $O_n$. We claim that

$$\mu\in\mathcal D\quad\Longleftrightarrow\quad
\mu\in O_n\text{ eventually, and } T_n(\mu)
\text{ converges weakly along that tail}. \tag{2}$$

For necessity, suppose $(u_n)_\#M_n(\mu)\Rightarrow G$ as in the definition of $\mathcal D$. Each marginal is a nondegenerate univariate extreme-value limit and thus $s_i(G)>0$. Continuity gives $s_i((u_n)_\#M_n(\mu))>0$ eventually. Positive affine equivariance implies $s_i(M_n(\mu))>0$ eventually, for all coordinates at once because $k$ is finite. Thus $\mu\in O_n$ eventually. Invariance and continuity give

$$T_n(\mu)=N((u_n)_\#M_n(\mu))\Rightarrow N(G).$$

Conversely, if the right-hand side of (2) holds with limiting law $G$, continuity implies $s_i(G)=\lim_n s_i(T_n(\mu))=1$ for every coordinate. Therefore no marginal of $G$ is degenerate. The affine maps $A_{M_n(\mu)}$ on the tail, extended by arbitrary positive affine maps (for example the identity) at the finitely many earlier indices, give exactly the normalizations required by the definition.

## The Borel class

The weak topology on $\mathcal P$ is Polish (separable and completely metrizable). Fix a complete metric $d$ inducing it. Write $\Sigma^0_1$ for open sets, $\Pi^0_1$ for closed sets, $\Sigma^0_{r+1}$ for countable unions of $\Pi^0_r$ sets, and $\Pi^0_{r+1}$ for countable intersections of $\Sigma^0_r$ sets. Write $\Delta^0_r=\Sigma^0_r\cap\Pi^0_r$.

Eventual availability of the normalized laws is the set

$$E=\bigcup_{q\geq1}\bigcap_{n\geq q}O_n\in\Sigma^0_3.$$

For positive integers $n,j,m$ let

$$C_{n,j,m}=\{\mu\in O_n\cap O_j:d(T_n(\mu),T_j(\mu))\leq1/m\}.$$

Continuity makes $C_{n,j,m}$ relatively closed in $O_n\cap O_j$. Let $K_{n,j,m}$ be its closure in $\mathcal P$. Then

$$K_{n,j,m}\cap O_n\cap O_j=C_{n,j,m}.$$

Define the set of closed-set Cauchy tests

$$C=\bigcap_{m\geq1}\bigcup_{q\geq1}\bigcap_{n,j\geq q}K_{n,j,m}\in\Pi^0_3.$$

On $E$, the $K$-tests agree with the $C_{n,j,m}$-tests after omitting finitely many indices. Specifically, choose $q_0$ with $\mu\in O_n$ for every $n\geq q_0$; for each test increase its $q$ to $\max(q,q_0)$. Thus $E\cap C$ expresses precisely the right-hand side of (2), because weak convergence is equivalent to being $d$-Cauchy. It follows that

$$\mathcal D=E\cap C\in\Delta^0_4.$$

Both $\Sigma^0_3$ and $\Pi^0_3$ are contained in $\Delta^0_4$ in metrizable spaces, and $\Delta^0_4$ is closed under finite intersections. This proves the theorem.

## Related Work

Leonetti and Khorrami Chokami (2022), Theorem 1.2, prove density and meagerness, not Borel measurability. Their original and revised preprints both explicitly raise the latter question. The univariate extreme-value classification and classical norming theory are established antecedents (de Haan and Ferreira, 2006, Chapter 1). The argument here uses continuous trimmed quantile averages and a countable closed-set characterization for the whole multivariate class, without prescribing a limiting extreme-value type.

Kebe, Oaks and Sy (2026) study rounded discrete maximum domains of attraction on $\mathcal P(\mathbb N)$ with the total variation metric. Their Proposition 2 and meagerness theorem establish density and meagerness of those rounded classes, rather than Borel measurability of $\mathcal D$ on $\mathbb R^k$. Petkov (2026), Theorem 1.4, studies impossibility of goodness-of-fit tests for the Hüsler–Reiss domain of attraction; Borel measurability there concerns the tests on samples, not the Borel class of the set of all parent laws. The present result is a proof of the Borel assertion and an upper bound only.

## AI Usage

OpenAI Dot developed the normalization argument, proof and exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original statement, mathematical proof, and scoped priority evidence.

## References

- P. Leonetti and A. Khorrami Chokami. The maximum domain of attraction of multivariate extreme value distributions is small. *Electronic Communications in Probability* 27 (2022), 1–8. [DOI:10.1214/22-ECP501](https://doi.org/10.1214/22-ECP501); [arXiv:2203.15761v1](https://arxiv.org/abs/2203.15761v1), [v2](https://arxiv.org/abs/2203.15761v2).
- L. de Haan and A. Ferreira. *Extreme Value Theory: An Introduction*. Springer, 2006. [DOI:10.1007/0-387-34471-3](https://doi.org/10.1007/0-387-34471-3).
- M. Kebe, A. Oaks, and D. Sy. A Baire Category Approach to Rounded Discrete Max Domains of Attraction. *Mathematics* 14(11) (2026), 1982. [DOI:10.3390/math14111982](https://doi.org/10.3390/math14111982).
- S. Petkov. Unconditional Impossibility of Consistent and Everywhere-Nontrivial Goodness-of-Fit Testing for the Hüsler–Reiss Domain of Attraction. [Hexagon:2612.00918v1](https://hexagonmath.org/2612.00918v1), 9 December 2026.
