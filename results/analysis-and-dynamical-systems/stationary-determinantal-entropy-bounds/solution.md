# Convergent Entropy Bounds for Stationary Determinantal Processes

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

We answer both parts of Question 9.4 of Lyons and Steif. On the line their entropy bounds from conditioning the remote past converge when the two geometric means are positive. The error is controlled by the excess of finite Toeplitz log determinants over their limiting linear terms. In all dimensions, with no geometric-mean assumption, a different lower bound uses one finite block and the eigenvalues of its kernel. It follows from the decrease of relative entropy under measurement.

## 1. Conditioning the remote past

Let $X$ be the stationary determinantal process on $\mathbb Z^d$ with symbol $f:\mathbb T^d\to[0,1]$. For finite $B$ its kernel is $K_B=(\widehat f(i-j))_{i,j\in B}$, using normalized Haar measure. In particular $\Pr(X_i=1\text{ for all }i\in B)=\det K_B$. Write $H$ for Shannon entropy in nats, $b(p)=-p\log p-(1-p)\log(1-p)$ for binary entropy with $0\log0=0$, and

$$
h(f)=\lim_{n\to\infty}\frac{H(X_{B_n})}{|B_n|},\qquad B_n=\{0,\ldots,n-1\}^d .
$$

In dimension one, Question 9.4 of Lyons and Steif [1] asks whether their lower bounds converge when both geometric means are positive. We use the conditional bounds of Proposition 6.10 and the discussion of Theorem 6.12 and (6.9) there. The question refers to Section 5, which supplies the domination estimates; the entropy calculation is in Section 6.

Given the last $j$ bits of the past, let $p_j$ be the conditional probability of $X_0=1$. Let $q_j$ be the limit obtained by additionally fixing the preceding $M$ bits to one and letting $M\to\infty$, and let $u_j$ use zeros instead. These quantities are functions of the observed $j$ bits. Write

$$
\alpha=\exp\!\int\log f,\qquad \beta=\exp\!\int\log(1-f),
 \qquad E_n(f)=\log\det K_{B_n}-n\log\alpha.
$$

**Theorem 1.** Suppose $d=1$ and $\alpha,\beta>0$. Put

$$
L_j=\mathbb E\min_{q_j\le t\le u_j}b(t),\qquad
 U_j=\mathbb E\max_{q_j\le t\le u_j}b(t).
$$

Then $L_j\uparrow h(f)$ and $U_j\downarrow h(f)$. More precisely, if
$C=\max_{\alpha\le t\le1-\beta}|b'(t)|$, then for $n\ge1$

$$
0\le U_n-L_n\le C\left(
 \sqrt{\frac{E_n(f)}{2n}}+\sqrt{\frac{E_n(1-f)}{2n}}\right).
$$

The minimum is the smaller of the two endpoint entropies. The maximum is the larger endpoint entropy unless the interval contains $1/2$, in which case it is $\log2$. In particular the expectation weights each interval by the actual probability of its observed word.

**Lemma 2.** Let $\mu_K$ denote the law on subsets of a finite set with determinantal kernel $K$. If $0<V\le K<I$, then

$$
D(\mu_K\Vert\mu_V)\le\log\det K-\log\det V,
$$

where $D$ denotes relative entropy.

*Proof.* For an exact occupied set $S$ with complement $A$, inclusion-exclusion gives

$$
\mu_K(S)=(-1)^{|A|}\det(K-I_A)=\det K\det[(K^{-1}-I)[A,A]],
$$

where $I_A$ projects onto the coordinates in $A$. The second equality follows by factoring $K$ and expanding along columns outside $A$. Since $0<K^{-1}-I\le V^{-1}-I$, the second determinant is at most its counterpart for $V$. Thus the claimed bound holds pointwise for the log likelihood ratio. □

*Proof of Theorem 1.* All finite compressions satisfy $0<K_B<I$ by positivity of $f,1-f$ almost everywhere. Conditioning on occupation at one site with diagonal $p$ and cross column $v$ changes the remaining kernel $R$ to $R-vv^*/p$; vacancy gives $R+vv^*/(1-p)$. These formulas follow by the Schur complement and complementation. They preserve strictness and show, after any finite common conditioning, that replacing an occupied site by a vacant site can only increase the probability of occupation at zero. Leaving that site unobserved gives a convex combination.

Thus $q_j,u_j$ exist by monotonicity in $M$. Replacing the nearest forced bit by its observed value and retaining the same more remote forced bits gives, on every past,

$$
q_j\le q_{j+1}\le p_{j+1}\le u_{j+1}\le u_j .
$$

Also $q_0=\alpha$, $u_0=1-\beta$ by the one-step prediction formula in [1, Theorem 5.3 and its proof]. The martingale limit $p_\infty$ satisfies $q_j\le p_\infty\le u_j$ almost surely and $h(f)=\mathbb E b(p_\infty)$ by the entropy chain rule.

Now condition the block $B_n$ on occupation at $-M,\ldots,-1$. Its kernel decreases in the positive-semidefinite order to a matrix $V_n\le K_{B_n}$. The determinant of the conditional kernel is the ratio

$$
\frac{\det K_{B_{M+n}}}{\det K_{B_M}}\longrightarrow\alpha^n
$$

by factoring into $n$ successive one-step probabilities. Hence $V_n>0$. The limiting law $\mu_{V_n}$ has all words positive. For each $j<n$ its conditional prediction at $j$ given the prefix of length $j$ is exactly $q_j$ evaluated on that prefix, by stationarity before conditioning and passage to the limit in finite probability ratios.

Apply Lemma 2 and the chain rule in the order $0,\ldots,n-1$. With all expectations under the original stationary law, and $D_{\rm bin}$ denoting Bernoulli relative entropy, we obtain

$$
E_n(f)\ge D(\mu_{K_{B_n}}\Vert\mu_{V_n})
   =\sum_{j=0}^{n-1}\mathbb E D_{\rm bin}(p_j\Vert q_j)
   \ge 2\sum_{j=0}^{n-1}\big(\mathbb E(p_j-q_j)\big)^2 .
$$

The last inequality uses $D_{\rm bin}(p\Vert q)\ge2(p-q)^2$, immediate by the second derivative in $p$, and Jensen's inequality. Since $\mathbb E p_j=\mathbb E p_\infty$ and $q_j$ increases,

$$
\mathbb E(p_\infty-q_n)\le\sqrt{E_n(f)/(2n)} .
$$

Complementing the process gives $\mathbb E(u_n-p_\infty)\le\sqrt{E_n(1-f)/(2n)}$. This proves the width estimate by the mean value theorem. Finally $E_n(f)/n\to0$ by averaging the logarithms of successive one-step probabilities tending to $\alpha>0$. The same holds for $1-f$. □

### Almost sure continuity on the line

For $\alpha,\beta>0$ the decreasing widths $u_j-q_j$ tend to zero almost surely. The function $\sup_j q_j$ is a version of the conditional probability given the past, continuous at each past with zero limiting width: the whole cylinder of length $j$ has values in the same interval $[q_j,u_j]$.

Conversely, for nontrivial $f$ (neither zero nor one almost everywhere), Lyons and Steif [1, Theorem 8.3, Corollary 8.4 and Question 9.8] give the obstruction from one-sided phase multiplicity when $\alpha\beta=0$. To see the failure of almost sure continuity directly when $\alpha=0$, the law after a past of $M$ ones tends on each fixed future block to all zeros by [1, Theorem 6.12]. Within any fixed past cylinder the lower bound obtained by forcing a more remote run of ones therefore tends to zero: replacing the observed bits by zeros only increases the conditional probability, and the denominator for that all-zero word tends to one. These finite cylinders all have positive probability, since each of $f$ and $1-f$ is positive on a set of positive measure and a nonzero trigonometric polynomial has only finitely many zeros on the circle. The essential infimum of $p_\infty$ on every past cylinder is consequently zero, by averaging over the refined cylinders. Any version can be continuous only where its value is zero, whereas $\mathbb E p_\infty>0$. Complementation covers $\beta=0$. Thus for nontrivial $f$ the condition $\alpha\beta>0$ is exact for the almost sure one-sided question in dimension one. This argument does not assert continuity at every past or address conditioning on both sides.

## 2. A finite-block bound in every dimension

The second part of [1, Question 9.4] asks for close lower bounds in higher dimensions. The next estimate uses no logarithmic integrability assumption. Here $\operatorname{tr}$ is the ordinary unnormalized matrix trace.

**Theorem 3.** For any cube $B=B_n$ in $\mathbb Z^d$ and any symbol $0\le f\le1$, set

$$
\delta_B^2=\int f^2-\frac{\operatorname{tr}(K_B^2)}{|B|}.
$$

Then $\delta_B\le1/2$, $\delta_{B_n}\to0$, and

$$
0\le\frac{H(X_B)}{|B|}-h(f)
 \le\frac{\operatorname{tr} b(K_B)}{|B|}-\int b(f)
 \le b(\delta_B).
$$

**Lemma 4.** Let a finite index set be partitioned into blocks $B_j$, let $K$ be any positive contraction, and let $L$ be obtained by setting all cross-block entries of $K$ to zero. For $X$ with law $\mu_K$,

$$
\sum_j H(X_{B_j})-H(X)\le\operatorname{tr} b(L)-\operatorname{tr} b(K).
$$

*Proof.* First suppose $0<K<I$. On the direct sum of the exterior powers of the coordinate space, including degree zero, form the density matrix

$$
\rho_K=\det(I-K)\bigoplus_{r=0}^{N}\bigwedge^r\!\big(K(I-K)^{-1}\big),
$$

where $N$ is the number of sites. In the basis indexed by subsets its diagonal is $\mu_K$: the $S$ entry is $\det(I-K)$ times the $S$ principal minor of $K(I-K)^{-1}$, by the exact-set formula of Lemma 2 applied to the complement. Define $\rho_L$ similarly. Measuring these matrices in that basis cannot increase relative entropy [2, Section 3.2, (14)]. Thus

$$
D(\mu_K\Vert\mu_L)\le
 \operatorname{Tr}\rho_K(\log\rho_K-\log\rho_L),
$$

where $\operatorname{Tr}$ is the trace on the exterior space.

For clarity, the finite calculation behind the quasi-free relative entropy formula [3, Proposition 5] is as follows. Diagonalize $L$ in a basis $v_i$ with eigenvalues $\lambda_i$. In the induced exterior basis $\rho_L$ is diagonal with independent Bernoulli weights of parameters $\lambda_i$. The diagonal of $\rho_K$ in that basis is again a determinantal law, now with kernel $K$ written in the $v_i$ basis. Its one-site means are $\langle Kv_i,v_i\rangle$. Consequently

$$
\operatorname{Tr}\rho_K\log\rho_L
 =\operatorname{tr}\big(K\log L+(I-K)\log(I-L)\big).
$$

As both logarithms are block diagonal, replacing $K$ by $L$ on the right does not change the trace, giving $-\operatorname{tr} b(L)$. The same calculation with $K$ alone gives $-\operatorname{tr} b(K)$. Finally $\mu_L$ is the product of the block marginals, so the classical relative entropy is the stated difference of Shannon entropies. Replace $K$ by $(1-2\epsilon)K+\epsilon I$ and let $\epsilon\downarrow0$ to allow singular endpoints by finite-dimensional continuity. □

*Proof of Theorem 3.* Let $v_j$ be an orthonormal eigenbasis for $K_B$ and $\lambda_j$ the eigenvalues. The densities $w_j$ given by the squared moduli of the Fourier polynomials of $v_j$ have integral one, sum to $|B|$ pointwise, and satisfy $\int f w_j=\lambda_j$. In particular,

$$
\frac1{|B|}\sum_j\int(f-\lambda_j)^2w_j=\delta_B^2
 \le\int f^2-\left(\int f\right)^2\le\frac14.
$$

Sample a frequency with density $w_j$. Using a common independent uniform variable generate two bits, with conditional parameters $f$ at that frequency and $\lambda_j$ respectively. Given the frequency, the first bit and their disagreement determine the second. Hence, by concavity,

$$
0\le b(\lambda_j)-\int b(f)w_j
 \le b\!\left(\int |f-\lambda_j|w_j\right).
$$

Averaging and using Cauchy–Schwarz and monotonicity of $b$ on $[0,1/2]$ gives the last bound of the theorem. Moreover

$$
\frac{\operatorname{tr}(K_B^2)}{|B|}
 =\sum_{t\in\mathbb Z^d}|\widehat f(t)|^2\frac{|B\cap(B+t)|}{|B|}
 \longrightarrow\int f^2
$$

as $n\to\infty$ by Parseval and dominated convergence. Thus the normalized matrix entropy tends to $\int b(f)$.

Tile $B_{mn}$ by $m^d$ translates of $B_n$. Apply Lemma 4, divide by $|B_{mn}|$ and let $m\to\infty$ with $n$ fixed. The large-cube terms tend to $h(f)$ and $\int b(f)$ respectively. The leftmost inequality follows by subadditivity. □

**AI usage.** OpenAI Dot developed the arguments and drafted this note.

## References

1. R. Lyons and J. E. Steif. [Stationary determinantal processes: phase multiplicity, Bernoullicity, entropy, and domination](https://rdlyons.pages.iu.edu/pdf/dyn.pdf#page=53). Duke Math. J. 120 (2003), 515–575. See [Section 6, Theorem 6.12 and (6.9)](https://rdlyons.pages.iu.edu/pdf/dyn.pdf#page=36), Questions 9.4 and 9.8.

2. D. Petz. [Monotonicity of quantum relative entropy revisited](https://arxiv.org/pdf/quant-ph/0209053#page=6). Section 3.2, equation (14).

3. B. Dierckx, M. Fannes and M. Pogorzelska. [Fermionic quasi-free states and maps in information theory](https://arxiv.org/pdf/0709.1061#page=11). Proposition 5.
