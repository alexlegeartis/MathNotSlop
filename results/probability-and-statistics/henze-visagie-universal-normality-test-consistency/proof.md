# Universal Consistency of the Henze–Visagie Normality Test (2019)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Original question and notation

Henze and Visagie [2019, arXiv:1901.03986v1 p. 10, Remark 3.2 Eq. (3.11)](https://arxiv.org/pdf/1901.03986v1#page=10), [2020 published pp. 1118–1119, Eq. (32) and Remark 1](https://doi.org/10.1007/s10463-019-00720-8), conjecture almost-sure divergence of their MGF differential statistic against every nonnormal alternative. The source assumes absolutely continuous iid observations; its Theorem 3 and Remark 2 prove the finite-MGF-neighborhood case.

Let $X_1,X_2,\ldots$ be iid in $\mathbb R^d$, $d\ge1$, with law $\mu$, not supported on any affine hyperplane. For a sample of full affine span put


$$
\bar X_n=n^{-1}\sum_jX_j,\quad S_n=n^{-1}\sum_j(X_j-\bar X_n)(X_j-\bar X_n)^{\mathsf T},
\quad Y_{n,j}=S_n^{-1/2}(X_j-\bar X_n).
$$


The symmetric positive definite inverse square root is well-defined. Write $\nu_n=n^{-1}\sum_j\delta_{Y_{n,j}}$ for the scaled empirical law (mean zero, covariance $I_d$), $M_n(t)=\int e^{t^{\mathsf T}y}d\nu_n(y)$, and let


$$
T_{n,\gamma}=n\int_{\mathbb R^d}\|\nabla M_n(t)-tM_n(t)\|^2e^{-\gamma\|t\|^2}\,dt,
\quad\gamma>0.
$$


Here $\|\cdot\|$ is the Euclidean norm. Each finite-sample statistic is finite. We prove for any nonnormal $\mu$ that $\liminf T_{n,\gamma}/n>0$ almost surely for every $\gamma>0$.

## Lemma 1: a vanishing local differential residual determines the Gaussian limit

Let $\nu_k$ be any sequence of finitely supported probabilities with mean zero and covariance $I_d$, and $M_k(t)=\int e^{t^{\mathsf T}y}\,d\nu_k(y)$. Put $B_r=\{t:\|t\|<r\}$, $\phi(t)=\exp(\|t\|^2/2)$. Suppose that


$$
\int_{B_1}\|\nabla M_k(t)-tM_k(t)\|^2dt\to0.
$$


Then $\nu_k\Rightarrow N_d(0,I_d)$.

Set $F_k=M_k/\phi$ and $c_k=|B_1|^{-1}\int_{B_1}F_k$, with $|B_r|$ denoting volume. We have $\nabla F_k=\phi^{-1}(\nabla M_k-tM_k)$, whose $L^2(B_1)$ norm tends to zero. Poincaré's inequality implies $\|F_k-c_k\|_2\to0$, hence $\|M_k-c_k\phi\|_2\to0$ on $B_1$, since $\phi$ is bounded there.

The following step determines $c_k$ without evaluating an $L^2$ limit at the origin. For each fixed $r\in(0,1]$, put $a_r=|B_r|^{-1}\int_{B_r}\phi$, $m_{k,r}=|B_r|^{-1}\int_{B_r}M_k$. Cauchy–Schwarz gives $m_{k,r}=c_k a_r+o(1)$. Convexity and $M_k(0)=1$ give by Jensen and midpoint averaging


$$
1\le m_{k,r},\qquad 2m_{k,r/2}\le1+m_{k,r}.
$$


At $r=1$, $2a_{1/2}-a_1\ge2-e^{1/2}>0$ bounds $c_k$. For any subsequential limit $c$, the same inequalities give $1\le c a_r$ and $c(2a_{r/2}-a_r)\le1$ for each fixed $r$. Letting $r\downarrow0$ yields $c=1$. Hence $M_k\to\phi$ in $L^2(B_1)$.

For $\|s\|\le1/2$, applying Jensen to the ball $s+B_{1/4}\subset B_1$ gives


$$
M_k(s)\le |B_{1/4}|^{-1}\int_{B_1}M_k(t)\,dt\le K
$$


for a finite common constant $K$. Consequently $M_k(2t)\le K$ for $\|t\|<1/4$. The fixed second moment $\int\|y\|^2d\nu_k=d$ ensures tightness. Take any weakly convergent subsequence $\nu_k\Rightarrow\nu$. For each $\|t\|<1/4$, the discarded integral of $e^{t^{\mathsf T}y}$ above level $L$ is bounded by $K/L$, both for $\nu_k$ and for $\nu$ (using weak lower semicontinuity for the second exponential moment). Weak convergence for the bounded continuous truncation and $L\to\infty$ yield $M_k(t)\to M_\nu(t)$. The latter is finite and continuous on $B_{1/4}$, for example using the integrable sum of exponentials at the vertices of a sufficiently small cube around each interior point as a dominator. A further subsequence of the $L^2(B_1)$ convergence gives almost-everywhere convergence to $\phi$. Thus $M_\nu=\phi$ a.e. on $B_{1/4}$, and then everywhere there by continuity. By the classical uniqueness of moment generating functions finite near zero, or by applying univariate uniqueness to all projections and Cramér–Wold, $\nu=N_d(0,I_d)$. Every weak subsequential limit is this law.

## Lemma 2: affine convergence of types

Suppose $\mu_k\Rightarrow\mu$, with $\mu$ of full affine span, and the affine-image laws $(A_kx+b_k)_\#\mu_k\Rightarrow\nu$, where $\#$ denotes the image measure and $\nu$ has full affine span. Then a subsequence of $A_k,b_k$ converges to $A,b$, with $A$ invertible and $\nu=(Ax+b)_\#\mu$.

Choose $d+1$ affinely independent support points $x_0,\ldots,x_d$ of $\mu$ and sufficiently small open balls $U_i$ around them that the difference matrix with columns $z_i-z_0$, $z_i\in U_i$, has uniformly bounded inverse. Portmanteau gives a common $\delta>0$ with $\mu_k(U_i)>\delta$ for all large $k$. Tight image laws give $R$ such that their mass outside the closed ball of radius $R$ is less than $\delta$. Thus for every $i$ one can choose $z_{k,i}\in U_i$ whose image satisfies $\|A_kz_{k,i}+b_k\|\le R$. Taking differences bounds each column of the image difference matrix by $2R$. Its original difference matrix has a uniformly bounded inverse, proving $A_k$ bounded. The estimate for $i=0$ bounds $b_k$. Pass to a subsequence converging to $A,b$; the affine maps converge uniformly on compact sets, and tightness together with ordinary weak convergence yields $\nu=(Ax+b)_\#\mu$. Singularity of $A$ would force $\nu$ onto a proper affine subspace, a contradiction. This is the classical affine convergence-of-types principle.

## Applying the lemmas

With probability one, the raw empirical laws $\mu_n=n^{-1}\sum_j\delta_{X_j}$ converge weakly to $\mu$, by the empirical law of large numbers. The sample also eventually has full affine span, since an iid sequence almost surely eventually visits each of $d+1$ small positive-probability neighborhoods of affinely independent support points. Work on this single event of probability one.

If $\liminf T_{n,\gamma}/n=0$, a subsequence $n_k$ has normalized statistic tending to zero. The weight satisfies $e^{-\gamma\|t\|^2}\ge e^{-\gamma}>0$ on $B_1$, so Lemma 1 gives $\nu_{n_k}\Rightarrow N_d(0,I_d)$. Since $\nu_{n_k}$ is the image of $\mu_{n_k}$ under $A_n=S_n^{-1/2}$, $b_n=-S_n^{-1/2}\bar X_n$, Lemma 2 implies that the standard Gaussian is an invertible affine image of $\mu$. That contradicts $\mu$ being nonnormal. Nonnegativity of the normalized test statistic proves that its lower limit is strictly positive (possibly infinite). The proof is pathwise on the same starting event for every $\gamma>0$.

For $\gamma>2$, the source's Theorem 1 establishes a finite null weak limit; tightness under the null gives bounded critical quantiles at every fixed nominal significance level. Under the alternative, the statistic diverges almost surely. No null calibration for $\gamma\le2$ is claimed.

## Prior and scope

The source proves the Gaussian differential characterization, finite-MGF lower bound and null limit. [Ebner–Henze (2020), §2.4](https://arxiv.org/pdf/2004.07332v1#page=8) reports the finite-MGF result. [Ebner–Henze–Strieder (2022)](https://arxiv.org/abs/2007.02596v1) study a distinct Fourier analogue. [Kubokawa (2024), §3.2](https://doi.org/10.1007/s42081-023-00239-6) attributes consistency of the univariate differential test to the original paper without a new proof of unrestricted alternatives; §7 notes the expectation-existence limitations of MGF arguments. The significance of our proof is precisely removing the raw moment assumptions for the differential test. Classical tools themselves are not claimed as new.

## AI Usage
OpenAI Dot developed the proof, searched related literature and prepared this note.

## AI Reviewers
A separate OpenAI Dot researcher independently reviewed the exact original question, mathematical proof and available related literature. No human or Lean review is claimed.
