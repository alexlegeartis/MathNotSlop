# Failure of Scalar Subsequence Convergence in $L_1[0,1]$ (1996)

**Alexey Kravatskiy**  
Assisted by OpenAI Dot.  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/)  
December 16, 2026

## Original Question

A sequence of strongly measurable functions $f_n:[0,1]\to X$ converges scalarly in measure to zero if $x^*f_n\to0$ in measure for each $x^*\in X^*$. For scalar convergence almost everywhere, the same evaluations tend to zero almost everywhere; the exceptional set may depend on $x^*$. Property $(D_\infty)$ asks for a subsequence that converges scalarly almost everywhere whenever a uniformly $L_\infty([0,1];X)$-bounded sequence converges scalarly in measure. Dilworth and Girardi had already ruled out the analogous property for $L_1$ with a uniform $L_p$ bound for every finite $p$. They asked about the remaining case in [Question 3.9, p. 13 (1996)](https://arxiv.org/pdf/math/9604212v1#page=13):

> Does $L_1$ enjoy $(D_\infty)$?

The same question is [Rodríguez, Problem 5.8](https://arxiv.org/pdf/1607.07787v1#page=15).

## The result

**Theorem.** There is a sequence of finite-valued maps $f_n:[0,1]_s\to L_1([0,1]_t)$ in the unit ball of $L_\infty([0,1]_s;L_1([0,1]_t))$ that is scalarly null in measure, but for every subsequence $(f_{n_k})$ there is one measurable $A\subset[0,1]_t$ with

$$
\int_A f_{n_k}(s)(t)\,dt\ge 5/12
\quad\text{for infinitely many }k,\quad\text{for almost every }s.
$$

Thus $L_1[0,1]$ fails $(D_\infty)$.

## Proof

On the $t$-interval take mutually independent uniform variables $U_n$ and symmetric signs $r_n$. On the $s$-interval take independent integers $J_n$ with $\lambda_s(J_n=j)=p_j=2^{-j}$ for $j\ge1$. All can be realized using disjoint groups of independent binary digits on the respective Lebesgue intervals. Put $q_j=2^{-3j}$ and set

$$
\phi_{n,j}=q_j^{-1}r_n\mathbf 1_{\{U_n\le q_j\}},\qquad
f_n(s)=
\begin{cases}
\phi_{n,J_n(s)},&J_n(s)\le n,\\
0,&J_n(s)>n.
\end{cases}
$$

Each $\phi_{n,j}$ has $L_1$ norm one. Thus $f_n$ is finite-valued, strongly measurable, and has $L_\infty([0,1]_s;L_1([0,1]_t))$ norm at most one.

For each fixed $j$, the sequence $\sqrt{q_j}\phi_{n,j}$ is orthonormal in $L_2([0,1]_t)$ because its terms are centered, independent, and normalized. For every $h\in L_\infty([0,1]_t)\subset L_2([0,1]_t)$, Bessel's inequality gives $\int h\phi_{n,j}\to0$ as $n\to\infty$. For any threshold $\delta>0$ and cutoff $M$, all pairings with $j\le M$ are eventually below $\delta$ in absolute value. The probability in $s$ that $|\int h f_n(s)|>\delta$ is then at most $\lambda_s(J_n>M)=2^{-M}$. This proves scalar convergence in measure.

Fix any increasing subsequence $(n_k)$. Define $j_k$ by $2^{j_k-1}\le k<2^{j_k}$. Then $j_k\le k\le n_k$, and

$$
\sum_k p_{j_k}=\sum_{j\ge1}2^{j-1}2^{-j}=\infty,\qquad
\sum_k q_{j_k}=\sum_{j\ge1}2^{j-1}2^{-3j}=\frac16.
$$

Set $E_k=\{U_{n_k}\le q_{j_k}\}$ and $C_{k-1}=\bigcup_{i<k}E_i$. Use the single test set

$$
A=\bigcup_{k\ge1}(E_k\setminus C_{k-1})\cap\{r_{n_k}=1\}.
$$

On the first part $E_k\setminus C_{k-1}$, the test integrates only the positive sign. On $E_k\cap C_{k-1}$, membership in $A$ is determined by the earlier variables, so the centered independent $r_{n_k}$ integrates to zero there. Independence also gives $\lambda_t(E_k\setminus C_{k-1})=q_{j_k}\lambda_t(C_{k-1}^c)$. Therefore

$$
\int_A \phi_{n_k,j_k}(t)\,dt=\frac12\lambda_t(C_{k-1}^c)\ge 5/12.
$$

The events $J_{n_k}=j_k$ are independent and their probabilities have divergent sum. By the second Borel–Cantelli lemma they occur infinitely often for almost every $s$. At every such occurrence $f_{n_k}(s)=\phi_{n_k,j_k}$. This establishes the theorem.

## Related Work

[Dilworth–Girardi (1996 preprint, 2001 journal), Theorem 3.8 and Corollary 4.11](https://arxiv.org/abs/math/9604212) had shown failure of $(D_\infty)$ for $C[0,1]$ and failure of $(D_p)$ for $L_1[0,1]$ for finite $p$, leaving the $L_\infty$-bounded endpoint as Question 3.9. Their Theorem 3.6 is positive for the different space $\ell_1$, even without a uniform $L_\infty$ bound. The counterexample here uses signed densities and measurable indicator tests, not point evaluations, and meets their finite-valued formulation.

## AI Usage

OpenAI Dot (GPT-6.3 Astra, Max reasoning) developed the construction, located the sources, and drafted the proof.

## AI Reviewers

A separate OpenAI Dot review independently checked the orthonormality argument, the single indicator test, and the almost-everywhere obstruction for arbitrary subsequences.
