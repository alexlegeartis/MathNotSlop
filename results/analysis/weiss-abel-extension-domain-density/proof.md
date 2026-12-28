# Weiss's Abel Extension Density Conjecture (1994)

## Abstract

We prove density of the generator domain in the strong Abel extension domain for every graph-bounded observation operator. Finite averages of Yosida approximants with harmonic weights converge in Weiss's supremum norm. Among any $r$ distinct integers, one lies at distance at least $(r-1)/2$ from the observation parameter. This elementary fact gives uniform control along the entire real resolvent ray.

## The question

Let $A$ generate a strongly continuous semigroup $T$ on a real or complex Banach space $X$. Let $Y$ be a normed space and $C:D(A)\to Y$ linear and bounded for the graph norm. Fix any real $a$ with $[a,\infty)\subset\rho(A)$, and write $R_s=(sI-A)^{-1}$ and $F_x(s)=sCR_sx$. Weiss [-@weiss1994, §5, pp. 40–43, (5.8)–(5.9)] takes $X_1=D(A)$. A vector $x\in X$ belongs to $D(C_\Lambda)$ exactly when the following limit exists in the norm of $Y$.

$$
 C_\Lambda x = \lim_{s\to+\infty}F_x(s).
$$

The norm on this domain is

$$
 \|x\|_\Lambda = \|x\|_X+\sup_{s\ge a}\|F_x(s)\|_Y.
$$

The parameter $s$ is real. In Weiss's Hilbert space setting $C$ is admissible. Only graph boundedness is needed below.

> **Conjecture.** $X_1$ is dense in $D(C_\Lambda)$.
>
> [Weiss, 1994, §5, p. 43, after (5.10)](https://www.researchgate.net/profile/George-Weiss/publication/227127333_Regular_linear_systems_with_feedback/links/09e4150fa87f0d95fc000000/Regular-linear-systems-with-feedback.pdf#page=21)

## Theorem 1

Write $H_n=\sum_{k=1}^n 1/k$. For integers $n>m>\max\{a,0\}$ with $H_n\ge 2H_m$, put $W=H_n-H_m$ and set

$$
 Q_{m,n}x=\frac1W\sum_{k=m+1}^n R_kx.
$$

Then $Q_{m,n}x\in D(A)$ and, for every $x\in D(C_\Lambda)$,

$$
 \|Q_{m,n}x-x\|_\Lambda\longrightarrow0\qquad(m\to\infty)
$$

uniformly in such $n$. In particular the conjecture holds.

Each summand lies in $D(A)$. The weights $1/(kW)$ of $kR_kx$ sum to one. Since $H_n\to\infty$, one can always use the least $n$ with $H_n\ge2H_m$. This choice works for all $x$.

## Resolvent bounds

We first show that $e_s=sR_sx-x\to0$ in $X$ for every $x\in X$. Given $\eta>0$, choose $d>0$ so that $\|T(t)x-x\|\le\eta$ on $[0,d]$. For large $s>0$,

$$
 g(t)=e^{-st}\bigl(T(t)sR_sx-x\bigr)
$$

has right derivative $se^{-st}(x-T(t)x)$, by $AR_sx=e_s$. The mean value inequality with majorant $\eta(1-e^{-st})$ gives $\|g(d)-g(0)\|\le\eta(1-e^{-sd})$. Since $g(0)=e_s$ and $g(d)=e^{-sd}(T(d)e_s+T(d)x-x)$,

$$
 (1-e^{-sd}\|T(d)\|)\|e_s\|\le\eta .
$$

Letting $s\to\infty$ and then $\eta\downarrow0$ proves the claim.

Since $AR_s=sR_s-I$, each $R_s$ is bounded into the graph, and $R_sx\to0$ there. For $z\in D(A)$, $sR_sz-z=R_sAz\to0$ in graph norm. Hence $D(A)\subset D(C_\Lambda)$ and $C_\Lambda z=Cz$.
In $R_sx=R_tx+(t-s)R_tR_sx$, absorb the last term for $s$ close to $t$ to obtain local boundedness in graph norm. By compactness and convergence at infinity, $CR_sx$ is bounded on the ray for every $x$. Uniform boundedness gives $K=\sup_{s\ge a}\|CR_s\|<\infty$. In particular (5.9) is finite on the strong domain.

## Uniform approximation

Fix $x\in D(C_\Lambda)$ and $\delta>0$. Choose $b\ge a$ so that $\|F_x(s)-F_x(k)\|\le\delta$ whenever $s,k\ge b$. For all sufficiently large integers $k$ we have $\|e_k\|\le\min\{1,\delta\}$ and

$$
 \sup_{a\le s\le b}\|F_{e_k}(s)\|\le\delta ,
$$

since $\|F_{e_k}(s)\|\le |s|K\|e_k\|$. For each $s\ge a$, put

$$
 u_k=\frac{\|F_{e_k}(s)\|-\delta}{k}.
$$

With $D=2K+\delta$ we claim two bounds uniform in $s$.

$$
 |s-k|u_k\le\delta,\qquad u_k\le D.\qquad (1)
$$

For $s\le b$ we have $u_k\le0$. For $s\ge b$, the resolvent identity gives

$$
 (k-s)F_{e_k}(s)=s\bigl(F_x(s)-F_x(k)\bigr).
$$

Taking norms and using $|s|\le k+|s-k|$ gives the first bound and hence the second if $|s-k|\ge1$. Otherwise $|s|\le2k$ gives $\|F_{e_k}(s)\|\le2kK$, even at $s=k$.

Of any $r\ge2$ remaining integers the extremes differ by at least $r-1$. Remove one at distance at least $(r-1)/2$ from $s$. Its $u_k$ is at most $2\delta/(r-1)\le4\delta/r$. Repeating and using $D$ for the last term gives

$$
 \sum_{k=m+1}^n u_k\le D+4\delta H_n.
$$

Since $Q_{m,n}x-x=W^{-1}\sum_{k=m+1}^n e_k/k$, its state norm is at most $\delta$, and

$$
 \|F_{Q_{m,n}x-x}(s)\|
 \le\delta+\frac{D+4\delta H_n}{W}.
$$

This is at most $10\delta$ as soon as $H_m\ge D/\delta$, because $W\ge H_m$ and $W\ge H_n/2$. The bound $11\delta$ in (5.9) proves Theorem 1. $\square$

## Related Work

Weiss [-@weiss1994, Theorem 5.2 and p. 43] proved density in the Cesàro domain and offered \$100 for the Abel question. Katsnelson and Weiss [-@katsnelsonweiss1995, Problem 2.6, p. 711] restated it. Their Theorem 1.1 with $p=2$ and the shift model of Example 2.7 give an obstruction to individual Yosida approximants. The Laplace transform $f(s)=CR_sx$ can satisfy $sf(s)\to0$ while $-s^2f'(s)=F_{sR_sx}(s)$ is unbounded. Estimate (1) allows one exceptional term in each sum.

Staffans and Weiss [-@staffansweiss2002, after Proposition 4.2] distinguish the weak and strong extensions and ask again about the strong one. Hadd and Rhandi [-@haddrhandi2008, p. 55, proof of Proposition 11] assert non-density. The passage they cite proposes density and gives no counterexample. Theorem 1 identifies their closure $\mathcal W_1$ with the full strong domain. We make no claim for weak Abel limits.

A search of 2025–2026 work through 28 December 2026, including AI-assisted manuscripts on arXiv, Hexagon and public repositories, found no other resolution of Problem 2.6 or earlier application of these weights to this problem. This search establishes no priority.

## AI Usage

OpenAI Dot found the question and derived the original logarithmic integral proof. OpenAI Codex (Astra 6.3, Max reasoning) found the discrete argument, revised the proof and formalized the theorem.

## AI Reviewers

An independent AI reviewer checked the original question, the integral proof and the 2008 remark. The revised finite-sum proof has been formally verified.
